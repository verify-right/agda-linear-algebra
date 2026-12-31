{-# OPTIONS --safe --without-K #-}
-- Reduction of a polynomial matrix to shifted weak Popov form
-- (Mulders–Storjohann).
--
-- While two rows i ≠ i′ have the same pivot column, with degrees e′ ≤ e
-- there, subtract c·x^(e − e′)·row i′ from row i, c the quotient of the
-- leading coefficients. The leading monomial cancels, so the key of the
-- leading monomial of row i strictly decreases (`step-decreases`), and the
-- sum of the ranks of the rows is a termination measure. The rank of a row is
-- 0 for the zero row and 1 + key otherwise; the sum of the shifted degrees
-- alone does not decrease when the pivot moves to an earlier column at the
-- same shifted degree.
--
-- `weak-popov B` returns B′ with distinct pivots and an invertible U with
-- U·B ≋ B′; hence B and B′ have the same row module (`span-to`,
-- `span-from` of `Matrix.Equivalence`). Zero rows are allowed in B and B′.
--
-- Reference: T. Mulders and A. Storjohann, J. Symbolic Comput. 35 (2003)
--   377–401, §2 (simple transformations, Algorithm WeakPopovForm).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  {n : ℕ} (w : ℕ) (s : Fin n → ℕ)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.Degree isField _≟_
open import LinearAlgebra.WeakPopov.PredictableDegree isField _≟_ inverse w s public
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (_+_; _*_; -_; +-identityˡ; -‿inverseʳ)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix; _≋_; I; sum; sum-cong-≋; sum-zero)
open import Matrix.Block polyRing using (Block; block; _≈ᴮ_; rows; pick; pick-p; pick-q; pick-other)
open import Matrix.Equivalence polyRing using (Pair; block-row; RowOp; Invertible; RowEquivalent; RowSpan; span-to; span-from; row-refl; row-step; row-trans)
open import Ring.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (zero; suc; _∸_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; acc)
open import Data.Fin.Base using (zero; suc)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Monomials.

mono : ℕ → A → Poly
mono zero c = const c
mono (suc k) c = 0# ∷ mono k c

private
  shiftBy : ℕ → Poly → Poly
  shiftBy zero p = p
  shiftBy (suc k) p = 0# ∷ shiftBy k p

  coeff-shiftBy : ∀ k p i → coeff (shiftBy k p) (k ℕ.+ i) ≡ coeff p i
  coeff-shiftBy zero p i = refl
  coeff-shiftBy (suc k) p i = coeff-shiftBy k p i

  mono-* : ∀ k c p → mono k c *ₚ p ≈ₚ shiftBy k (c · p)
  mono-* zero c p = ≈-trans (*-comm (const c) p) (*-const p c)
  mono-* (suc k) c p = ≈-trans (shift-* (mono k c) p) (cons-cong refl (mono-* k c p))

  mono-degree : ∀ k {c} → c ≢ 0# → Degree (mono k c) k
  mono-degree zero nz = degree-at nz λ { (suc i) _ → refl }
  mono-degree (suc k) nz = degree-at (leading (mono-degree k nz)) λ { (suc i) (s≤s lt) → above (mono-degree k nz) i lt }

------------------------------------------------------------------------
-- The rank of a row.

private
  rank-of : ∀ {v} → RowView v → ℕ
  rank-of (zero-row _) = 0
  rank-of (lead j e _) = suc (key j e)

rank : Row → ℕ
rank v = rank-of (row-view v)

rank-lead : ∀ {v j e} → Lead v j e → rank v ≡ suc (key j e)
rank-lead {v} {j} {e} L = go (row-view v)
  where
  go : (r : RowView v) → rank-of r ≡ suc (key j e)
  go (zero-row z) = lead-nonzero L z
  go (lead j′ e′ M) with lead-unique M L
  ... | refl , refl = refl

-- A row whose monomials all have smaller keys has smaller rank.
rank-below : ∀ {v K} → (∀ j e → coeff (v j) e ≢ 0# → key j e < K) → rank v ≤ K
rank-below {v} {K} h = go (row-view v)
  where
  go : (r : RowView v) → rank-of r ≤ K
  go (zero-row _) = z≤n
  go (lead j e L) = h j e (leading (pivot L))

------------------------------------------------------------------------
-- The simple transformation.

module Cancel {u v : Row} {j e e′} (L : Lead u j e) (M : Lead v j e′) (le : e′ ≤ e) where
  private
    lv = coeff (v j) e′
    inv = inverse lv (leading (pivot M))

  scalar : A
  scalar = coeff (u j) e * proj₁ inv

  factor : Poly
  factor = mono (e ∸ e′) scalar

  result : Row
  result k = u k +ₚ (-ₚ (factor *ₚ v k))

  private
    scalar-cancels : scalar * lv ≡ coeff (u j) e
    scalar-cancels = trans (R.*-assoc _ _ _)
      (trans (cong (coeff (u j) e *_) (trans (R.*-comm _ _) (proj₂ inv))) (R.*-identityʳ _))
      where module R = CommutativeRing Ring

    scalar-nonzero : scalar ≢ 0#
    scalar-nonzero z = leading (pivot L) (trans (sym scalar-cancels) (trans (cong (_* lv) z) (CommutativeRing.zeroˡ Ring lv)))

    multiple : Lead (λ k → factor *ₚ v k) j e
    multiple = subst (Lead _ j) (ℕP.m∸n+n≡m le) (lead-* (mono-degree (e ∸ e′) scalar-nonzero) M)

    top-coefficient : coeff (factor *ₚ v j) e ≡ coeff (u j) e
    top-coefficient = trans (at (mono-* (e ∸ e′) scalar (v j)) e)
      (trans (cong (coeff (shiftBy (e ∸ e′) (scalar · v j))) (sym (ℕP.m∸n+n≡m le)))
      (trans (cong (coeff (shiftBy (e ∸ e′) (scalar · v j))) refl)
      (trans (coeff-shiftBy (e ∸ e′) (scalar · v j) e′) (trans (coeff-· scalar (v j) e′) scalar-cancels))))

    coeff-result : ∀ k i → coeff (result k) i ≡ coeff (u k) i + - coeff (factor *ₚ v k) i
    coeff-result k i = trans (coeff-+ (u k) _ i) (cong (λ z → coeff (u k) i + z) (coeff-neg (factor *ₚ v k) i))

    neg-zero : - 0# ≡ 0#
    neg-zero = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)

    cancelled : coeff (result j) e ≡ 0#
    cancelled = trans (coeff-result j e) (trans (cong (λ c → coeff (u j) e + - c) top-coefficient) (-‿inverseʳ _))

    both-zero : ∀ k i → coeff (u k) i ≡ 0# → coeff (factor *ₚ v k) i ≡ 0# → coeff (result k) i ≡ 0#
    both-zero k i a b = trans (coeff-result k i) (trans (cong₂ (λ x y → x + - y) a b) (-‿inverseʳ 0#))

    below : ∀ k i → coeff (result k) i ≢ 0# → key k i < key j e
    below k i nz with key k i ℕP.<? key j e
    ... | yes lt = lt
    ... | no ge with coeff (u k) i ≟ 0# | coeff (factor *ₚ v k) i ≟ 0#
    ...   | yes a | yes b = ⊥-elim (nz (both-zero k i a b))
    ...   | no a | _ = ⊥-elim (at-top (ℕP.≤-antisym (largest L k i a) (ℕP.≮⇒≥ ge)))
      where
      at-top : key k i ≡ key j e → ⊥
      at-top eq with key-column {e = i} {e′ = e} eq
      ... | refl with key-exponent {j} {i} {e} eq
      ...   | refl = nz cancelled
    ...   | yes _ | no b = ⊥-elim (at-top (ℕP.≤-antisym (largest multiple k i b) (ℕP.≮⇒≥ ge)))
      where
      at-top : key k i ≡ key j e → ⊥
      at-top eq with key-column {e = i} {e′ = e} eq
      ... | refl with key-exponent {j} {i} {e} eq
      ...   | refl = nz cancelled

  step-decreases : rank result < rank u
  step-decreases = subst (rank result <_) (sym (rank-lead L)) (s≤s (rank-below below))

------------------------------------------------------------------------
-- The row operation row p ← row p − f · row q.

subtract : Poly → Pair
subtract f = record
  { forward = block (const 1#) (-ₚ f) [] (const 1#)
  ; backward = block (const 1#) f [] (const 1#)
  ; back-forth = record
    { ≈a = solve 1 (λ x → con (+ 1) :* con (+ 1) :+ x :* con (+ 0) := con (+ 1)) P.≈-refl f
    ; ≈b = solve 1 (λ x → con (+ 1) :* (:- x) :+ x :* con (+ 1) := con (+ 0)) P.≈-refl f
    ; ≈c = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) P.≈-refl
    ; ≈d = solve 1 (λ x → con (+ 0) :* (:- x) :+ con (+ 1) :* con (+ 1) := con (+ 1)) P.≈-refl f
    }
  ; forth-back = record
    { ≈a = solve 1 (λ x → con (+ 1) :* con (+ 1) :+ (:- x) :* con (+ 0) := con (+ 1)) P.≈-refl f
    ; ≈b = solve 1 (λ x → con (+ 1) :* x :+ (:- x) :* con (+ 1) := con (+ 0)) P.≈-refl f
    ; ≈c = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) P.≈-refl
    ; ≈d = solve 1 (λ x → con (+ 0) :* x :+ con (+ 1) :* con (+ 1) := con (+ 1)) P.≈-refl f
    }
  }
  where module P = CommutativeRing polyRing using () renaming (refl to ≈-refl)

------------------------------------------------------------------------
-- The algorithm.

total : ∀ {m} → (Fin m → ℕ) → ℕ
total {zero} f = 0
total {suc m} f = f zero ℕ.+ total (f ∘ suc)

private
  total-≤ : ∀ {m} (f g : Fin m → ℕ) → (∀ i → f i ≤ g i) → total f ≤ total g
  total-≤ {zero} f g h = z≤n
  total-≤ {suc m} f g h = ℕP.+-mono-≤ (h zero) (total-≤ (f ∘ suc) (g ∘ suc) (h ∘ suc))

  total-< : ∀ {m} (f g : Fin m → ℕ) → (∀ i → f i ≤ g i) → ∀ p → f p < g p → total f < total g
  total-< f g h zero lt = ℕP.+-mono-<-≤ lt (total-≤ (f ∘ suc) (g ∘ suc) (h ∘ suc))
  total-< f g h (suc p) lt = ℕP.+-mono-≤-< (h zero) (total-< (f ∘ suc) (g ∘ suc) (h ∘ suc) p lt)

measure : ∀ {m} → Rows m → ℕ
measure B = total (rank ∘ B)

-- Two different rows with the same pivot column, the second of smaller degree.
record Clash {m} (B : Rows m) : Set where
  field
    p q : Fin m
    p≢q : p ≢ q
    column : Fin n
    high low : ℕ
    lead-p : Lead (B p) column high
    lead-q : Lead (B q) column low
    ordered : low ≤ high

private
  Shared : ∀ {m} → Rows m → Fin m → Fin m → Set
  Shared B i i′ = i ≢ i′ × Σ (Fin n) λ j → Σ ℕ λ e → Σ ℕ λ e′ → Lead (B i) j e × Lead (B i′) j e′

  shared? : ∀ {m} (B : Rows m) i i′ → Dec (Shared B i i′)
  shared? B i i′ with i FinP.≟ i′
  ... | yes eq = no λ h → proj₁ h eq
  ... | no i≢ = go (row-view (B i)) (row-view (B i′))
    where
    go : RowView (B i) → RowView (B i′) → Dec (Shared B i i′)
    go (zero-row z) _ = no λ { (_ , _ , _ , _ , L , _) → lead-nonzero L z }
    go (lead _ _ _) (zero-row z) = no λ { (_ , _ , _ , _ , _ , M) → lead-nonzero M z }
    go (lead j e L) (lead j′ e′ M) with j FinP.≟ j′
    ... | yes refl = yes (i≢ , j , e , e′ , L , M)
    ... | no j≢ = no λ { (_ , k , _ , _ , L′ , M′) →
          j≢ (trans (proj₁ (lead-unique L L′)) (sym (proj₁ (lead-unique M M′)))) }

  clash-or-popov : ∀ {m} (B : Rows m) → Clash B ⊎ Popov B
  clash-or-popov B with FinP.any? (λ i → FinP.any? (shared? B i))
  ... | yes (i , i′ , i≢ , j , e , e′ , L , M) = inj₁ (order (ℕP.≤-total e′ e))
    where
    order : e′ ≤ e ⊎ e ≤ e′ → Clash B
    order (inj₁ le) = record { p≢q = i≢ ; lead-p = L ; lead-q = M ; ordered = le }
    order (inj₂ le) = record { p≢q = i≢ ∘ sym ; lead-p = M ; lead-q = L ; ordered = le }
  ... | no none = inj₂ popov
    where
    popov : Popov B
    popov i i′ j e e′ L M with i FinP.≟ i′
    ... | yes eq = eq
    ... | no i≢ = ⊥-elim (none (i , i′ , i≢ , j , e , e′ , L , M))

record Reduced {m} (B : Rows m) : Set where
  field
    form : Rows m
    equivalent : RowEquivalent B form
    popov : Popov form

private
  module Step {m} (B : Rows m) (C : Clash B) where
    open Clash C
    open Cancel lead-p lead-q ordered

    op : RowOp m
    op = block-row (subtract factor) p≢q

    next : Rows m
    next = RowOp.act op B

    row-p : next p ≈ʳ result
    row-p k = subst (λ z → z ≈ₚ result k) (sym (pick-p p q))
      (solve 3 (λ x y f → con (+ 1) :* x :+ (:- f) :* y := x :+ (:- (f :* y))) (CommutativeRing.refl polyRing)
        (B p k) (B q k) factor)

    other : ∀ i → i ≢ p → next i ≈ʳ B i
    other i i≢p k = at-row (i FinP.≟ q)
      where
      at-row : Dec (i ≡ q) → next i k ≈ₚ B i k
      at-row (no i≢q) = subst (λ z → z ≈ₚ B i k) (sym (pick-other p q i i≢p i≢q)) ≈-refl
      at-row (yes refl) = subst (λ z → z ≈ₚ B q k) (sym (pick-q p q p≢q))
        (solve 2 (λ x y → con (+ 0) :* x :+ con (+ 1) :* y := y) (CommutativeRing.refl polyRing) (B p k) (B q k))

    rank-cong : ∀ {u v} → u ≈ʳ v → rank u ≡ rank v
    rank-cong {u} {v} eq = go (row-view v)
      where
      go : (r : RowView v) → rank u ≡ rank-of r
      go (zero-row z) = ℕP.n≤0⇒n≡0 (rank-below {u} λ j e nz → ⊥-elim (nz (trans (at (eq j) e) (at (z j) e))))
      go (lead j e L) = rank-lead (lead-cong (λ k → ≈-sym (eq k)) L)

    decreases : measure next < measure B
    decreases = total-< _ _ weak p strict
      where
      strict : rank (next p) < rank (B p)
      strict = subst (_< rank (B p)) (sym (rank-cong row-p)) step-decreases
      weak : ∀ i → rank (next i) ≤ rank (B i)
      weak i = at-row (i FinP.≟ p)
        where
        at-row : Dec (i ≡ p) → rank (next i) ≤ rank (B i)
        at-row (yes eq) = subst (λ r → rank (next r) ≤ rank (B r)) (sym eq) (ℕP.<⇒≤ strict)
        at-row (no i≢p) = ℕP.≤-reflexive (rank-cong (other i i≢p))

  reduce : ∀ {m} (B : Rows m) → Acc _<_ (measure B) → Reduced B
  reduce B (acc more) = go (clash-or-popov B)
    where
    go : Clash B ⊎ Popov B → Reduced B
    go (inj₂ P) = record { form = B ; equivalent = row-refl ; popov = P }
    go (inj₁ C) = record
      { form = Reduced.form tail
      ; equivalent = row-trans (row-step (Step.op B C) row-refl) (Reduced.equivalent tail)
      ; popov = Reduced.popov tail
      }
      where
      tail = reduce (Step.next B C) (more (Step.decreases B C))

weak-popov : ∀ {m} (B : Rows m) → Reduced B
weak-popov B = reduce B (<-wellFounded (measure B))

------------------------------------------------------------------------
-- The bounded part of the row module of independent rows.

private
  identity-diagonal : ∀ {m} (i : Fin m) → I i i ≈ₚ const 1#
  identity-diagonal zero = ≈-refl
  identity-diagonal (suc i) = identity-diagonal i

  difference-sum : ∀ {m} (a b c : Fin m → Poly) →
    sum (λ i → (a i +ₚ (-ₚ b i)) *ₚ c i) ≈ₚ sum (λ i → a i *ₚ c i) +ₚ (-ₚ sum (λ i → b i *ₚ c i))
  difference-sum {zero} a b c = ≈-refl
  difference-sum {suc m} a b c = ≈-trans (+-cong ≈-refl (difference-sum (a ∘ suc) (b ∘ suc) (c ∘ suc)))
    (solve 5 (λ x y z u v → (x :+ (:- y)) :* z :+ (u :+ (:- v)) := (x :* z :+ u) :+ (:- (y :* z :+ v)))
      (CommutativeRing.refl polyRing) (a zero) (b zero) (c zero) _ _)

Independent : ∀ {m} → Rows m → Set
Independent B = ∀ a → ZeroRow (combine a B) → ∀ i → Zero (a i)

bounded-cong : ∀ {t u v} → u ≈ʳ v → Bounded t u → Bounded t v
bounded-cong eq b j e nz = b j e λ z → nz (trans (sym (at (eq j) e)) z)

module Dimension (1≢0 : 1# ≢ 0#) {m} (B : Rows m) (independent-rows : Independent B) (t : ℕ) where
  open Reduced (weak-popov B) public
  private
    U = RowEquivalent.U equivalent
    certificate = RowEquivalent.row-certificate equivalent
    U-invertible = RowEquivalent.U-invertible equivalent
    V = Invertible.inverse U-invertible

  -- No row of the reduced form vanishes: the rows of U are not zero.
  private
    nonzero : ∀ i → ¬ ZeroRow (form i)
    nonzero i z = 1≢0 (at one-zero 0)
      where
      row-zero : ∀ l → Zero (U i l)
      row-zero = independent-rows (U i) λ j → ≈-trans (certificate i j) (z j)
      one-zero : const 1# ≈ₚ []
      one-zero = ≈-trans (≈-sym (identity-diagonal i))
        (≈-trans (≈-sym (Invertible.right U-invertible i i))
        (≈-trans (sum-cong-≋ {m} (λ l → zero-* (V l i) (row-zero l))) (sum-zero m)))

  private
    leading-data : ∀ i → Σ (Fin n) λ j → Σ ℕ λ e → Lead (form i) j e
    leading-data i = go (row-view (form i))
      where
      go : RowView (form i) → Σ (Fin n) λ j → Σ ℕ λ e → Lead (form i) j e
      go (zero-row z) = ⊥-elim (nonzero i z)
      go (lead j e L) = j , e , L

  open Basis form popov (λ i → proj₁ (leading-data i)) (λ i → proj₁ (proj₂ (leading-data i)))
    (λ i → proj₂ (proj₂ (leading-data i))) t public

  -- The elements of the row module of B of shifted degree at most t are the
  -- combinations Σ (encode c i)·form i, each for one c.
  sound : ∀ c → RowSpan B (combine (encode c) form) × Bounded t (combine (encode c) form)
  sound c = span-from equivalent (encode c , λ j → ≈-refl) , encode-bounded c

  complete : ∀ v → RowSpan B v → Bounded t v → ∃ λ c → combine (encode c) form ≈ʳ v
  complete v span bounded = c , λ j → ≈-trans (sum-cong-≋ {m} (λ i → *-cong (same i) ≈-refl)) (eq j)
    where
    reduced-span = span-to equivalent span
    a = proj₁ reduced-span
    eq = proj₂ reduced-span
    found = encode-surjective a (bounded-cong (λ j → ≈-sym (eq j)) bounded)
    c = proj₁ found
    same = proj₂ found

  unique : ∀ c c′ → combine (encode c) form ≈ʳ combine (encode c′) form → ∀ i → encode c i ≈ₚ encode c′ i
  unique c c′ eq i = sub-zero _ _ (independent difference zero-difference i)
    where
    difference : Fin m → Poly
    difference i = encode c i +ₚ (-ₚ encode c′ i)
    zero-difference : ZeroRow (combine difference form)
    zero-difference j = ≈-trans (difference-sum (encode c) (encode c′) (λ i → form i j))
      (≈-trans (+-cong (eq j) ≈-refl) (sub-self (combine (encode c′) form j)))
