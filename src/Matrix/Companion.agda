{-# OPTIONS --safe --without-K #-}
-- The companion matrix of a monic polynomial and f(C) = 0.
--
-- Let f = g₀ + g₁X + … + g_{m}X^m + X^{m+1}, n = m + 1, and let C be the
-- n × n matrix with C e_j = e_{j+1} for j < m and C e_m = −Σ gₖ eₖ
-- (`C`). Horner evaluation gives f(C) = `H n 0` with
--   H 0 j = I,   H (k+1) j = g_j·I + C·H k (j+1)       (`H`).
-- Theorem `companion-annihilates`: every entry of H n 0 is 0, over any
-- commutative ring. Proof without Cayley–Hamilton, on the cyclic basis
-- e_j = C^j e₀:
--  * each H k j commutes with C (`H-comm`, by induction on k);
--  * the last column of the tail H 1 m is determined directly, and the
--    column j of H (m+1−j) j is r_j = (−g₀, …, −g_{j−1}, 0, …, 0)
--    (`column`): g_j e_j + C·(H·e_j) = g_j e_j + H·C e_j = g_j e_j + r_{j+1};
--  * hence column 0 of f(C) is r₀ = 0, and column j+1 is f(C)·C e_j =
--    C·f(C) e_j = 0 (`annihilates-column`).
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
--   University Press, 2013, Section 3.3 (companion matrices); the cyclic-
--   basis argument is the standard proof that the minimal polynomial of a
--   companion matrix is f.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Matrix.Companion {c ℓ} (R : CommutativeRing c ℓ) (m : ℕ) (g : ℕ → CommutativeRing.Carrier R) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (suc; _<_; _≤_; s≤s; z≤n; _<ᵇ_; _≮_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _,_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as F using (Fin; inject₁; fromℕ; fromℕ<; toℕ)
open import Data.Fin.Properties using (_≟_; toℕ-injective; toℕ-inject₁; toℕ-fromℕ; toℕ-fromℕ<; toℕ<n)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; sum; sum-cong-≋; sum-zero; delta-left; delta-right; *-distribˡ-sum; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Matrix.CauchyBinet R using (I-diag; I-off)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

n : ℕ
n = suc m

last : Fin n
last = fromℕ m

ng : ℕ → Carrier
ng k = - g k

-- Shift down by one row: (sh X)ᵢ = X_{i−1}, with a zero first row.
sh : Matrix n n → Matrix n n
sh X F.zero j = 0#
sh X (F.suc i) j = X (inject₁ i) j

C : Matrix n n
C i j = sh I i j + ng (toℕ i) * I last j

private
  I-last : ∀ (J : Fin n) → toℕ J < m → I last J ≈ 0#
  I-last J lt = I-off (λ eq → ℕP.<-irrefl (P.sym (P.trans (P.sym (toℕ-fromℕ m)) (P.cong toℕ eq))) lt)

  sh-left : ∀ X i j → sum {n} (λ l → sh I i l * X l j) ≈ sh X i j
  sh-left X F.zero j = trans (sum-cong-≋ {n} (λ l → zeroˡ (X l j))) (sum-zero n)
  sh-left X (F.suc i) j = delta-left (inject₁ i) (λ l → X l j)

  -- (C·X)ᵢⱼ = (sh X)ᵢⱼ + (−gᵢ)·X_{last,j}
  C-left : ∀ (X : Matrix n n) i j → (C · X) i j ≈ sh X i j + ng (toℕ i) * X last j
  C-left X i j = begin
    sum {n} (λ l → (sh I i l + ng (toℕ i) * I last l) * X l j)
      ≈⟨ sum-cong-≋ {n} (λ l → trans (distribʳ (X l j) (sh I i l) (ng (toℕ i) * I last l)) (+-cong refl (*-assoc (ng (toℕ i)) (I last l) (X l j)))) ⟩
    sum {n} (λ l → sh I i l * X l j + ng (toℕ i) * (I last l * X l j))
      ≈⟨ ∑-distrib-+ {n} (λ l → sh I i l * X l j) (λ l → ng (toℕ i) * (I last l * X l j)) ⟩
    sum {n} (λ l → sh I i l * X l j) + sum {n} (λ l → ng (toℕ i) * (I last l * X l j))
      ≈⟨ +-cong (sh-left X i j) (trans (sym (*-distribˡ-sum {n} (ng (toℕ i)) (λ l → I last l * X l j))) (*-congˡ (delta-left last (λ l → X l j)))) ⟩
    sh X i j + ng (toℕ i) * X last j ∎

  Succ : Fin n → Fin n → Set
  Succ J K = toℕ K ≡ suc (toℕ J)

  sh-I : ∀ {J K} → Succ J K → ∀ l → sh I l J ≈ I l K
  sh-I {J} {K} s F.zero = sym (I-off (λ eq → ℕP.0≢1+n (P.trans (P.cong toℕ eq) s)))
  sh-I {J} {K} s (F.suc l) with inject₁ l ≟ J
  ... | yes P.refl = trans (I-diag (inject₁ l)) (sym (trans (reflexive (P.cong (I (F.suc l)) K≡)) (I-diag (F.suc l))))
    where K≡ : K ≡ F.suc l
          K≡ = toℕ-injective (P.trans s (P.cong suc (toℕ-inject₁ l)))
  ... | no ne = trans (I-off ne) (sym (I-off (λ eq → ne (toℕ-injective (P.trans (toℕ-inject₁ l) (ℕP.suc-injective (P.trans (P.cong toℕ eq) s)))))))

  -- Right multiplication by C moves column J to column K = J + 1 (J < m).
  C-right : ∀ (X : Matrix n n) {J K} → Succ J K → toℕ J < m → ∀ i → (X · C) i J ≈ X i K
  C-right X {J} {K} s lt i = begin
    sum {n} (λ l → X i l * (sh I l J + ng (toℕ l) * I last J))
      ≈⟨ sum-cong-≋ {n} (λ l → distribˡ (X i l) (sh I l J) (ng (toℕ l) * I last J)) ⟩
    sum {n} (λ l → X i l * sh I l J + X i l * (ng (toℕ l) * I last J))
      ≈⟨ ∑-distrib-+ {n} (λ l → X i l * sh I l J) (λ l → X i l * (ng (toℕ l) * I last J)) ⟩
    sum {n} (λ l → X i l * sh I l J) + sum {n} (λ l → X i l * (ng (toℕ l) * I last J))
      ≈⟨ +-cong A B ⟩
    X i K + 0#
      ≈⟨ +-identityʳ _ ⟩
    X i K ∎
    where
    A : sum {n} (λ l → X i l * sh I l J) ≈ X i K
    A = begin
      sum {n} (λ l → X i l * sh I l J) ≈⟨ sum-cong-≋ {n} (λ l → *-congˡ {X i l} (sh-I {J} {K} s l)) ⟩
      sum {n} (λ l → X i l * I l K) ≈⟨ delta-right K (λ l → X i l) ⟩
      X i K ∎
    B : sum {n} (λ l → X i l * (ng (toℕ l) * I last J)) ≈ 0#
    B = begin
      sum {n} (λ l → X i l * (ng (toℕ l) * I last J)) ≈⟨ sum-cong-≋ {n} (λ l → trans (*-congˡ {X i l} (trans (*-congˡ {ng (toℕ l)} (I-last J lt)) (zeroʳ _))) (zeroʳ _)) ⟩
      sum {n} (λ l → 0#) ≈⟨ sum-zero n ⟩
      0# ∎

H : ℕ → ℕ → Matrix n n
H ℕ.zero j = I
H (suc k) j a b = g j * I a b + (C · H k (suc j)) a b

private
  scale-left : ∀ (c : Carrier) (Z X : Matrix n n) a b →
    sum {n} (λ l → (c * I a l + Z a l) * X l b) ≈ c * X a b + (Z · X) a b
  scale-left c Z X a b = begin
    sum {n} (λ l → (c * I a l + Z a l) * X l b)
      ≈⟨ sum-cong-≋ {n} (λ l → trans (distribʳ (X l b) (c * I a l) (Z a l)) (+-cong (*-assoc c (I a l) (X l b)) refl)) ⟩
    sum {n} (λ l → c * (I a l * X l b) + Z a l * X l b)
      ≈⟨ ∑-distrib-+ {n} (λ l → c * (I a l * X l b)) (λ l → Z a l * X l b) ⟩
    sum {n} (λ l → c * (I a l * X l b)) + sum {n} (λ l → Z a l * X l b)
      ≈⟨ +-cong (trans (sym (*-distribˡ-sum {n} c (λ l → I a l * X l b))) (*-congˡ (delta-left a (λ l → X l b)))) refl ⟩
    c * X a b + (Z · X) a b ∎

  scale-right : ∀ (c : Carrier) (X Z : Matrix n n) a b →
    sum {n} (λ l → X a l * (c * I l b + Z l b)) ≈ c * X a b + (X · Z) a b
  scale-right c X Z a b = begin
    sum {n} (λ l → X a l * (c * I l b + Z l b))
      ≈⟨ sum-cong-≋ {n} (λ l → trans (distribˡ (X a l) (c * I l b) (Z l b))
           (+-cong (solve 3 (λ x c δ → x :* (c :* δ) := c :* (x :* δ)) refl (X a l) c (I l b)) refl)) ⟩
    sum {n} (λ l → c * (X a l * I l b) + X a l * Z l b)
      ≈⟨ ∑-distrib-+ {n} (λ l → c * (X a l * I l b)) (λ l → X a l * Z l b) ⟩
    sum {n} (λ l → c * (X a l * I l b)) + sum {n} (λ l → X a l * Z l b)
      ≈⟨ +-cong (trans (sym (*-distribˡ-sum {n} c (λ l → X a l * I l b))) (*-congˡ (delta-right b (λ l → X a l)))) refl ⟩
    c * X a b + (X · Z) a b ∎

-- Every tail of the Horner scheme commutes with C.
H-comm : ∀ k j → (H k j · C) ≋ (C · H k j)
H-comm ℕ.zero j a b = trans (·-identityˡ C a b) (sym (·-identityʳ C a b))
H-comm (suc k) j a b = begin
  (H (suc k) j · C) a b
    ≈⟨ scale-left (g j) (C · H k (suc j)) C a b ⟩
  g j * C a b + ((C · H k (suc j)) · C) a b
    ≈⟨ +-cong refl (·-assoc C (H k (suc j)) C a b) ⟩
  g j * C a b + (C · (H k (suc j) · C)) a b
    ≈⟨ +-cong refl (sum-cong-≋ {n} (λ l → *-congˡ {C a l} (H-comm k (suc j) l b))) ⟩
  g j * C a b + (C · (C · H k (suc j))) a b
    ≈⟨ scale-right (g j) C (C · H k (suc j)) a b ⟨
  (C · H (suc k) j) a b ∎

------------------------------------------------------------------------
-- The columns of the Horner tails.

-- r j = (−g₀, …, −g_{j−1}, 0, …, 0).
rr : ℕ → ℕ → Carrier
rr j k = if k <ᵇ j then ng k else 0#

private
  ite-T : ∀ b {x y : Carrier} → T b → (if b then x else y) ≡ x
  ite-T true _ = P.refl

  ite-F : ∀ b {x y : Carrier} → (T b → ⊥) → (if b then x else y) ≡ y
  ite-F false _ = P.refl
  ite-F true nb = ⊥-elim (nb tt)

  rr-yes : ∀ {j k} → k < j → rr j k ≡ ng k
  rr-yes {j} {k} lt = ite-T (k <ᵇ j) (ℕP.<⇒<ᵇ lt)

  rr-no : ∀ {j k} → k ≮ j → rr j k ≡ 0#
  rr-no {j} {k} ge = ite-F (k <ᵇ j) (λ t → ge (ℕP.<ᵇ⇒< k j t))

  tl : toℕ last ≡ m
  tl = toℕ-fromℕ m

  sh-I-last : ∀ i → sh I i last ≈ 0#
  sh-I-last F.zero = refl
  sh-I-last (F.suc i) = I-off (λ eq → ℕP.<-irrefl (P.trans (P.cong toℕ eq) tl)
    (P.subst (_< m) (P.sym (toℕ-inject₁ i)) (ℕ.s<s⁻¹ (toℕ<n (F.suc i)))))

  -- The top tail H 1 m = g_m·I + C: its last column is r_m.
  col-last : ∀ i → H 1 (toℕ last) i last ≈ rr (toℕ last) (toℕ i)
  col-last i with i ≟ last
  ... | yes P.refl = begin
    g (toℕ last) * I last last + (C · I) last last
      ≈⟨ +-cong refl (·-identityʳ C last last) ⟩
    g (toℕ last) * I last last + (sh I last last + ng (toℕ last) * I last last)
      ≈⟨ +-cong (*-congˡ (I-diag last)) (+-cong (sh-I-last last) (*-congˡ (I-diag last))) ⟩
    g (toℕ last) * 1# + (0# + ng (toℕ last) * 1#)
      ≈⟨ solve 1 (λ x → x :* con (+ 1) :+ (con (+ 0) :+ (:- x) :* con (+ 1)) := con (+ 0)) refl (g (toℕ last)) ⟩
    0#
      ≈⟨ reflexive (P.sym (rr-no {toℕ last} {toℕ last} (ℕP.<-irrefl P.refl))) ⟩
    rr (toℕ last) (toℕ last) ∎
  ... | no ne = begin
    g (toℕ last) * I i last + (C · I) i last
      ≈⟨ +-cong refl (·-identityʳ C i last) ⟩
    g (toℕ last) * I i last + (sh I i last + ng (toℕ i) * I last last)
      ≈⟨ +-cong (*-congˡ (I-off ne)) (+-cong (sh-I-last i) (*-congˡ (I-diag last))) ⟩
    g (toℕ last) * 0# + (0# + ng (toℕ i) * 1#)
      ≈⟨ solve 2 (λ x y → x :* con (+ 0) :+ (con (+ 0) :+ y :* con (+ 1)) := y) refl (g (toℕ last)) (ng (toℕ i)) ⟩
    ng (toℕ i)
      ≈⟨ reflexive (P.sym (rr-yes lt)) ⟩
    rr (toℕ last) (toℕ i) ∎
    where lt : toℕ i < toℕ last
          lt = ℕP.≤∧≢⇒< (P.subst (toℕ i ≤_) (P.sym tl) (ℕ.s≤s⁻¹ (toℕ<n i))) (λ eq → ne (toℕ-injective eq))

  -- Column J of the tail starting at index toℕ J (of length d + 1) is r_J.
  column : ∀ d (J : Fin n) → toℕ J ℕ.+ d ≡ m → ∀ i → H (suc d) (toℕ J) i J ≈ rr (toℕ J) (toℕ i)
  column ℕ.zero J e i = P.subst (λ x → H 1 (toℕ x) i x ≈ rr (toℕ x) (toℕ i)) (P.sym J≡last) (col-last i)
    where J≡last : J ≡ last
          J≡last = toℕ-injective (P.trans (P.trans (P.sym (ℕP.+-identityʳ (toℕ J))) e) (P.sym tl))
  column (suc d) J e i = begin
    g j * I i J + (C · H (suc d) (suc j)) i J
      ≈⟨ +-cong refl (sym (H-comm (suc d) (suc j) i J)) ⟩
    g j * I i J + (H (suc d) (suc j) · C) i J
      ≈⟨ +-cong refl (C-right (H (suc d) (suc j)) {J} {K} sK lt i) ⟩
    g j * I i J + H (suc d) (suc j) i K
      ≈⟨ +-cong refl ih ⟩
    g j * I i J + rr (suc j) (toℕ i)
      ≈⟨ final ⟩
    rr j (toℕ i) ∎
    where
    j = toℕ J
    e′ : suc (j ℕ.+ d) ≡ m
    e′ = P.trans (P.sym (ℕP.+-suc j d)) e
    lt : j < m
    lt = P.subst (j <_) e′ (s≤s (ℕP.m≤m+n j d))
    K : Fin n
    K = fromℕ< (s≤s lt)
    sK : toℕ K ≡ suc j
    sK = toℕ-fromℕ< (s≤s lt)
    ih : H (suc d) (suc j) i K ≈ rr (suc j) (toℕ i)
    ih = P.subst (λ t → H (suc d) t i K ≈ rr t (toℕ i)) sK (column d K (P.trans (P.cong (ℕ._+ d) sK) e′) i)
    final : g j * I i J + rr (suc j) (toℕ i) ≈ rr j (toℕ i)
    final with ℕP.<-cmp (toℕ i) j
    ... | tri< a _ _ = trans (+-cong (*-congˡ (I-off (λ q → ℕP.<-irrefl (P.cong toℕ q) a))) (reflexive (rr-yes (ℕP.<-trans a (ℕP.n<1+n j)))))
                         (trans (solve 2 (λ x y → x :* con (+ 0) :+ y := y) refl (g j) (ng (toℕ i))) (reflexive (P.sym (rr-yes a))))
    ... | tri≈ _ q _ = trans (+-cong (*-congˡ (trans (reflexive (P.cong (I i) (P.sym (toℕ-injective q)))) (I-diag i)))
                                     (reflexive (rr-yes (ℕP.≤-reflexive (P.cong suc q)))))
                         (trans (+-cong refl (reflexive (P.cong ng q)))
                           (trans (solve 1 (λ x → x :* con (+ 1) :+ (:- x) := con (+ 0)) refl (g j)) (reflexive (P.sym (rr-no (λ x → ℕP.<-irrefl q x))))))
    ... | tri> _ _ b = trans (+-cong (*-congˡ (I-off (λ q → ℕP.<-irrefl (P.sym (P.cong toℕ q)) b))) (reflexive (rr-no (λ x → ℕP.≤⇒≯ b x))))
                         (trans (solve 1 (λ x → x :* con (+ 0) :+ con (+ 0) := con (+ 0)) refl (g j)) (reflexive (P.sym (rr-no (λ x → ℕP.<-asym b x)))))

  col-zero : ∀ i → H n 0 i F.zero ≈ 0#
  col-zero i = trans (column m F.zero P.refl i) (reflexive (rr-no {0} {toℕ i} (λ ())))

  zero-col : ∀ k (J : Fin n) → toℕ J ≤ k → ∀ i → H n 0 i J ≈ 0#
  zero-col k F.zero _ i = col-zero i
  zero-col (suc k) (F.suc J′) le i = begin
    H n 0 i (F.suc J′)
      ≈⟨ sym (C-right (H n 0) {K} {F.suc J′} sK lt i) ⟩
    (H n 0 · C) i K
      ≈⟨ H-comm n 0 i K ⟩
    (C · H n 0) i K
      ≈⟨ C-left (H n 0) i K ⟩
    sh (H n 0) i K + ng (toℕ i) * H n 0 last K
      ≈⟨ +-cong shz (trans (*-congˡ ih′) (zeroʳ _)) ⟩
    0# + 0#
      ≈⟨ +-identityˡ 0# ⟩
    0# ∎
    where
    K : Fin n
    K = inject₁ J′
    sK : toℕ (F.suc J′) ≡ suc (toℕ K)
    sK = P.cong suc (P.sym (toℕ-inject₁ J′))
    lt : toℕ K < m
    lt = P.subst (_< m) (P.sym (toℕ-inject₁ J′)) (toℕ<n J′)
    ih : ∀ r → H n 0 r K ≈ 0#
    ih = zero-col k K (P.subst (_≤ k) (P.sym (toℕ-inject₁ J′)) (ℕ.s≤s⁻¹ le))
    ih′ = ih last
    shz′ : ∀ r → sh (H n 0) r K ≈ 0#
    shz′ F.zero = refl
    shz′ (F.suc i′) = ih (inject₁ i′)
    shz = shz′ i

-- f(C) = 0 for the monic f = g₀ + … + g_m X^m + X^(m+1).
companion-annihilates : ∀ i j → H n 0 i j ≈ 0#
companion-annihilates i j = zero-col (toℕ j) j ℕP.≤-refl i
