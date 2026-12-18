{-# OPTIONS --safe --without-K #-}
-- Smith normal form over an effective Euclidean domain.
--
-- Input: a commutative ring R with
--   * a Euclidean structure (`Algebra.EuclideanDomain.Euclidean`): a measure
--     ν, decidable equality to 0, and division with remainder;
--   * `strict`: if b divides a ≠ 0 and a does not divide b, then ν b < ν a;
--   * `ν-mul`: ν a ≤ ν (a·b) for a, b ≠ 0.
-- `smith A` returns D with U·A·V = D for invertible U, V (`Equivalent`), and
-- a proof that D is diagonal with each entry dividing the next (`Smith`).
-- Termination: each Bézout step replaces the pivot by a gcd that is a proper
-- divisor of it, so ν of the pivot strictly decreases; the recursion runs on
-- that measure as fuel.
--
-- Difference from `Integer.Smith`: over a general Euclidean domain there is no
-- canonical choice among associates, so the pivots are only nonzero, not
-- normalized. The integer version returns positive pivots.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, Theorem 4.2
--   (elementary divisors over a principal ring);
--   H. J. S. Smith (1861), On systems of linear indeterminate equations and
--   congruences, Phil. Trans. R. Soc. 151, 293–326.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; _<_; _≤_)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.EuclideanSmith {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open Algebra.EuclideanDomain.Euclidean E
open Algebra.EuclideanMeasure R E using (Measure)
open Measure M
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (any?)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Matrix.Base semiring
open import Matrix.Block R using (rows; cols; scale-rows)
open import Matrix.Equivalence R
open import Matrix.Corner R
open import Matrix.RingOperations R using (gcd-pair; gcd-top; gcd-bottom; add-pair; swap-pair)
open import Algebra.CoprimePower R using (GCD)
open import Algebra.EuclideanDomain R using (gcd-cert)

------------------------------------------------------------------------
-- Divisibility.

infix 4 _∥_
_∥_ : Carrier → Carrier → Set _
a ∥ b = ∃ λ x → b ≈ a * x

∥-refl : ∀ {a} → a ∥ a
∥-refl = 1# , sym (*-identityʳ _)

∥-trans : ∀ {a b d} → d ∥ a → a ∥ b → d ∥ b
∥-trans {a} {b} {d} (x , e) (y , f) = x * y , trans f (trans (*-congʳ e) (*-assoc d x y))

∥-cong : ∀ {a b b′} → b ≈ b′ → a ∥ b → a ∥ b′
∥-cong e (x , f) = x , trans (sym e) f

∥-zero : ∀ {a} → a ∥ 0#
∥-zero {a} = 0# , sym (zeroʳ a)

-- Divisibility is decidable: divide and test the remainder.
div? : ∀ a b → ¬ (a ≈ 0#) → Dec (a ∥ b)
div? a b a≢0 with divmod b a a≢0
... | q , r , b≈ , inj₁ r≈0 = yes (q , exact r≈0)
  where
  exact : r ≈ 0# → b ≈ a * q
  exact e = trans b≈ (trans (+-congˡ e) (+-identityʳ _))
... | q , r , b≈ , inj₂ νr<νa with zero? r
...   | yes r≈0 = yes (q , trans b≈ (trans (+-congˡ r≈0) (+-identityʳ _)))
...   | no r≢0 = no not-div
  where
  -- If a divided b then r = b − a·q = a·(y − q) would be a nonzero multiple
  -- of a with ν r < ν a, contradicting ν-mul.
  not-div : ¬ (a ∥ b)
  not-div (y , b≈ay) = NP.<-irrefl P.refl (NP.<-transˡ νr<νa bound)
    where
    x = y + - q
    r≈ax : r ≈ a * x
    r≈ax = begin
      r                       ≈⟨ solve 3 (λ u v w → w := (w :+ v :* u) :+ (:- (v :* u))) refl q a r ⟩
      (r + a * q) + - (a * q) ≈⟨ +-congʳ (trans (+-comm r (a * q)) (sym b≈)) ⟩
      b + - (a * q)           ≈⟨ +-congʳ b≈ay ⟩
      a * y + - (a * q)       ≈⟨ solve 3 (λ p u v → p :* u :+ (:- (p :* v)) := p :* (u :+ (:- v))) refl a y q ⟩
      a * x                   ∎
    x≢0 : ¬ (x ≈ 0#)
    x≢0 e = r≢0 (trans r≈ax (trans (*-congˡ e) (zeroʳ a)))
    bound : ν a ≤ ν r
    bound = NP.≤-trans (ν-mul a x a≢0 x≢0) (NP.≤-reflexive (P.sym (ν-cong r≈ax)))

------------------------------------------------------------------------
-- Divisibility of the entries of U·A·V.

∥-sum : ∀ {k} d (f : Fin k → Carrier) → (∀ l → d ∥ f l) → d ∥ sum f
∥-sum {ℕ.zero} d f h = ∥-zero
∥-sum {ℕ.suc k} d f h with h Fin.zero | ∥-sum d (λ l → f (Fin.suc l)) (λ l → h (Fin.suc l))
... | x , e | y , g = x + y , trans (+-cong e g) (sym (distribˡ d x y))

∥-mulʳ : ∀ {d a} b → d ∥ a → d ∥ a * b
∥-mulʳ {d} {a} b (x , e) = x * b , trans (*-congʳ e) (*-assoc d x b)

∥-mulˡ : ∀ {d b} a → d ∥ b → d ∥ a * b
∥-mulˡ {d} {b} a h = ∥-cong (*-comm b a) (∥-mulʳ a h)

∥-sandwich : ∀ {m k l n} d (U : Matrix m k) (A : Matrix k l) (V : Matrix l n) →
  (∀ i j → d ∥ A i j) → ∀ i j → d ∥ (U · A · V) i j
∥-sandwich d U A V h i j = ∥-sum d _ (λ p → ∥-mulʳ (V p j) (∥-sum d _ (λ q → ∥-mulˡ (U i q) (h q p))))

------------------------------------------------------------------------
-- The Smith form: diagonal, each entry dividing all later entries.

data Smith : ∀ {m n} → Matrix m n → Set (c ⊔ ℓ) where
  no-rows : ∀ {n} (A : Matrix 0 n) → Smith A
  no-cols : ∀ {m} (A : Matrix m 0) → Smith A
  zeros : ∀ {m n} (A : Matrix m n) → A ≋ O → Smith A
  pivot : ∀ {m n} {A : Matrix (ℕ.suc m) (ℕ.suc n)} (d : Carrier) (D : Matrix m n) →
    ¬ (d ≈ 0#) → A ≋ corner d D → (∀ i j → d ∥ D i j) → Smith D → Smith A

record Result {m n} (A : Matrix m n) : Set (c ⊔ ℓ) where
  field
    D : Matrix m n
    equivalent : Equivalent A D
    normal : Smith D
open Result public

------------------------------------------------------------------------
-- The pivot loop, on a matrix with nonzero top-left entry.

record Reduced {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) : Set (c ⊔ ℓ) where
  field
    C : Matrix (ℕ.suc m) (ℕ.suc n)
    to-C : Equivalent B C
    g : Carrier
    g≢0 : ¬ (g ≈ 0#)
    rest : Matrix m n
    shape : C ≋ corner g rest
    divides-rest : ∀ i j → g ∥ rest i j
open Reduced

reduced-trans : ∀ {m n} {B B′ : Matrix (ℕ.suc m) (ℕ.suc n)} → Equivalent B B′ → Reduced B′ → Reduced B
reduced-trans e r = record
  { C = C r ; to-C = eq-trans e (to-C r) ; g = g r ; g≢0 = g≢0 r ; rest = rest r
  ; shape = shape r ; divides-rest = divides-rest r }

private
  -- The gcd of a ≠ 0 and b is a proper divisor of a when a ∤ b, so its
  -- measure is smaller; and it is nonzero.
  gcd-divides-a : ∀ {a b} (G : GCD a b) → GCD.g G ∥ a
  gcd-divides-a G = GCD.a₁ G , GCD.a≈ G

  gcd-divides-b : ∀ {a b} (G : GCD a b) → GCD.g G ∥ b
  gcd-divides-b G = GCD.b₁ G , GCD.b≈ G

  gcd-smaller : ∀ {a b} (G : GCD a b) → ¬ (a ≈ 0#) → ¬ (a ∥ b) → ν (GCD.g G) < ν a
  gcd-smaller G a≢0 nd = strict a≢0 (gcd-divides-a G) (λ a∥g → nd (∥-trans a∥g (gcd-divides-b G)))

  gcd-nonzero : ∀ {a b} (G : GCD a b) → ¬ (a ≈ 0#) → ¬ (GCD.g G ≈ 0#)
  gcd-nonzero {a} G a≢0 e = a≢0 (trans (GCD.a≈ G) (trans (*-congʳ e) (zeroˡ (GCD.a₁ G))))

  bound-step : ∀ {g a f} → g < a → a < ℕ.suc f → g < f
  bound-step g<a a<sf = NP.<-≤-trans g<a (ℕ.s≤s⁻¹ a<sf)

  -- x + (−q)·p = 0 when p divides x with quotient q.
  vanish : ∀ x p → (d : p ∥ x) → x + (- proj₁ d) * p ≈ 0#
  vanish x p (q , e) = trans (+-cong e (sym (RP.-‿distribˡ-* q p)))
    (trans (+-congʳ (*-comm p q)) (-‿inverseʳ (q * p)))
    where import Algebra.Properties.Ring ring as RP

  all-div : ∀ {k} p (f : Fin k → Carrier) → ¬ (p ≈ 0#) →
    ¬ (∃ λ i → ¬ (p ∥ f i)) → ∀ i → p ∥ f i
  all-div p f nz none i with div? p (f i) nz
  ... | yes d = d
  ... | no nd = ⊥-elim (none (i , nd))

  all-div₂ : ∀ {m n} p (f : Fin m → Fin n → Carrier) → ¬ (p ≈ 0#) →
    ¬ (∃ λ i → ∃ λ j → ¬ (p ∥ f i j)) → ∀ i j → p ∥ f i j
  all-div₂ p f nz none i = all-div p (f i) nz (λ { (j , nd) → none (i , j , nd) })

  -- Change the divisor along an equality.
  ∥-mono : ∀ {a a′ b} → a ≈ a′ → a ∥ b → a′ ∥ b
  ∥-mono e (x , f) = x , trans f (*-congʳ e)

  add-entries : ∀ x y → 1# * x + 1# * y ≈ x + y
  add-entries x y = +-cong (*-identityˡ x) (*-identityˡ y)

-- One pass: clear the first column and row, then check the interior.
loop : ∀ {m n} fuel (B : Matrix (ℕ.suc m) (ℕ.suc n)) → ν (B Fin.zero Fin.zero) < fuel →
  ¬ (B Fin.zero Fin.zero ≈ 0#) → Reduced B
loop ℕ.zero B () nz
loop (ℕ.suc f) B bound nz with any? (λ i → ¬? (div? (B Fin.zero Fin.zero) (B (Fin.suc i) Fin.zero) nz))
... | yes (i , bad) = reduced-trans (eq-row-step op refl-equivalent) (loop f B′ bound′ nz′)
  where
  G = gcd-cert E (B Fin.zero Fin.zero) (B (Fin.suc i) Fin.zero)
  op = block-row (gcd-pair G) {Fin.zero} {Fin.suc i} (λ ())
  B′ = rows (Pair.forward (gcd-pair G)) Fin.zero (Fin.suc i) B
  top : B′ Fin.zero Fin.zero ≈ GCD.g G
  top = gcd-top G
  bound′ : ν (B′ Fin.zero Fin.zero) < f
  bound′ = NP.≤-<-trans (NP.≤-reflexive (ν-cong top)) (bound-step (gcd-smaller G nz bad) bound)
  nz′ : ¬ (B′ Fin.zero Fin.zero ≈ 0#)
  nz′ e = gcd-nonzero G nz (trans (sym top) e)
... | no col-ok with any? (λ j → ¬? (div? (B Fin.zero Fin.zero) (B Fin.zero (Fin.suc j)) nz))
...   | yes (j , bad) = reduced-trans (eq-col-step op refl-equivalent) (loop f B′ bound′ nz′)
  where
  G = gcd-cert E (B Fin.zero Fin.zero) (B Fin.zero (Fin.suc j))
  op = block-col (gcd-pair G) {Fin.zero} {Fin.suc j} (λ ())
  B′ = cols (Pair.forward (gcd-pair G)) Fin.zero (Fin.suc j) B
  top : B′ Fin.zero Fin.zero ≈ GCD.g G
  top = gcd-top G
  bound′ : ν (B′ Fin.zero Fin.zero) < f
  bound′ = NP.≤-<-trans (NP.≤-reflexive (ν-cong top)) (bound-step (gcd-smaller G nz bad) bound)
  nz′ : ¬ (B′ Fin.zero Fin.zero ≈ 0#)
  nz′ e = gcd-nonzero G nz (trans (sym top) e)
...   | no row-ok = interior
  where
  p = B Fin.zero Fin.zero
  col-div = all-div p (λ i → B (Fin.suc i) Fin.zero) nz col-ok
  row-div = all-div p (λ j → B Fin.zero (Fin.suc j)) nz row-ok
  S₁ = sweep-rows (λ i → - proj₁ (col-div i)) B
  S₂ = sweep-cols (λ j → - proj₁ (row-div j)) S₁
  to-S₂ : Equivalent B S₂
  to-S₂ = eq-col-step (sweep-col _) (eq-row-step (sweep-row _) refl-equivalent)
  rest₀ : Matrix _ _
  rest₀ i j = S₂ (Fin.suc i) (Fin.suc j)
  shape₀ : S₂ ≋ corner p rest₀
  shape₀ Fin.zero Fin.zero = refl
  shape₀ Fin.zero (Fin.suc j) = vanish _ p (row-div j)
  shape₀ (Fin.suc i) Fin.zero = vanish _ p (col-div i)
  shape₀ (Fin.suc i) (Fin.suc j) = refl
  interior : Reduced B
  interior with any? (λ i → any? (λ j → ¬? (div? p (rest₀ i j) nz)))
  ... | no ok = record
    { C = S₂ ; to-C = to-S₂ ; g = p ; g≢0 = nz ; rest = rest₀
    ; shape = shape₀ ; divides-rest = all-div₂ p rest₀ nz ok }
  ... | yes (i , j , bad) = reduced-trans (eq-col-step op′ (eq-row-step op to-S₂)) (loop f T′ bound′ nz′)
    where
    op = block-row add-pair {Fin.zero} {Fin.suc i} (λ ())
    T = rows (Pair.forward add-pair) Fin.zero (Fin.suc i) S₂
    T₀₀ : T Fin.zero Fin.zero ≈ p
    T₀₀ = trans (add-entries (S₂ Fin.zero Fin.zero) (S₂ (Fin.suc i) Fin.zero))
      (trans (+-congˡ (shape₀ (Fin.suc i) Fin.zero)) (+-identityʳ p))
    T₀ⱼ : T Fin.zero (Fin.suc j) ≈ rest₀ i j
    T₀ⱼ = trans (add-entries (S₂ Fin.zero (Fin.suc j)) (S₂ (Fin.suc i) (Fin.suc j)))
      (trans (+-congʳ (shape₀ Fin.zero (Fin.suc j))) (+-identityˡ _))
    G = gcd-cert E (T Fin.zero Fin.zero) (T Fin.zero (Fin.suc j))
    op′ = block-col (gcd-pair G) {Fin.zero} {Fin.suc j} (λ ())
    T′ = cols (Pair.forward (gcd-pair G)) Fin.zero (Fin.suc j) T
    top : T′ Fin.zero Fin.zero ≈ GCD.g G
    top = gcd-top G
    nzT : ¬ (T Fin.zero Fin.zero ≈ 0#)
    nzT e = nz (trans (sym T₀₀) e)
    badT : ¬ (T Fin.zero Fin.zero ∥ T Fin.zero (Fin.suc j))
    badT d = bad (∥-cong T₀ⱼ (∥-mono T₀₀ d))
    bound′ : ν (T′ Fin.zero Fin.zero) < f
    bound′ = NP.≤-<-trans (NP.≤-reflexive (ν-cong top))
      (bound-step (NP.<-≤-trans (gcd-smaller G nzT badT) (NP.≤-reflexive (ν-cong T₀₀))) bound)
    nz′ : ¬ (T′ Fin.zero Fin.zero ≈ 0#)
    nz′ e = gcd-nonzero G nzT (trans (sym top) e)

------------------------------------------------------------------------
-- Moving a nonzero entry to the top left.

record Front {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) (i : Fin (ℕ.suc m)) (j : Fin (ℕ.suc n)) : Set (c ⊔ ℓ) where
  field
    moved : Matrix (ℕ.suc m) (ℕ.suc n)
    to-moved : Equivalent B moved
    corner-entry : moved Fin.zero Fin.zero ≈ B i j
open Front

-- Swap column j to the front, then row i.
front : ∀ {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) i j → Front B i j
front {m} {n} B i j = record
  { moved = rowswap i B₁
  ; to-moved = row-equiv i (col-equiv j)
  ; corner-entry = trans (row-entry i B₁) (col-entry j i)
  }
  where
  colswap : Fin (ℕ.suc n) → Matrix (ℕ.suc m) (ℕ.suc n) → Matrix (ℕ.suc m) (ℕ.suc n)
  colswap Fin.zero X = X
  colswap (Fin.suc j) X = cols (Pair.forward swap-pair) Fin.zero (Fin.suc j) X
  rowswap : Fin (ℕ.suc m) → Matrix (ℕ.suc m) (ℕ.suc n) → Matrix (ℕ.suc m) (ℕ.suc n)
  rowswap Fin.zero X = X
  rowswap (Fin.suc i) X = rows (Pair.forward swap-pair) Fin.zero (Fin.suc i) X
  B₁ = colswap j B
  -- The swap block [[0,1],[1,0]] picks the second entry.
  pick-second : ∀ x y → 0# * x + 1# * y ≈ y
  pick-second x y = trans (+-congʳ (zeroˡ x)) (trans (+-identityˡ _) (*-identityˡ y))
  col-equiv : ∀ j → Equivalent B (colswap j B)
  col-equiv Fin.zero = refl-equivalent
  col-equiv (Fin.suc j) = eq-col-step (block-col swap-pair {Fin.zero} {Fin.suc j} (λ ())) refl-equivalent
  col-entry : ∀ j i → colswap j B i Fin.zero ≈ B i j
  col-entry Fin.zero i = refl
  col-entry (Fin.suc j) i = pick-second (B i Fin.zero) (B i (Fin.suc j))
  row-equiv : ∀ i → Equivalent B B₁ → Equivalent B (rowswap i B₁)
  row-equiv Fin.zero e = e
  row-equiv (Fin.suc i) e = eq-row-step (block-row swap-pair {Fin.zero} {Fin.suc i} (λ ())) e
  row-entry : ∀ i (X : Matrix (ℕ.suc m) (ℕ.suc n)) → rowswap i X Fin.zero Fin.zero ≈ X i Fin.zero
  row-entry Fin.zero X = refl
  row-entry (Fin.suc i) X = pick-second (X Fin.zero Fin.zero) (X (Fin.suc i) Fin.zero)

------------------------------------------------------------------------
-- The algorithm.

smith : ∀ {m n} (A : Matrix m n) → Result A
smith {ℕ.zero} A = record { D = A ; equivalent = refl-equivalent ; normal = no-rows A }
smith {ℕ.suc m} {ℕ.zero} A = record { D = A ; equivalent = refl-equivalent ; normal = no-cols A }
smith {ℕ.suc m} {ℕ.suc n} A with any? (λ i → any? (λ j → ¬? (zero? (A i j))))
... | no none = record { D = A ; equivalent = refl-equivalent ; normal = zeros A all-zero }
  where
  all-zero : A ≋ O
  all-zero i j with zero? (A i j)
  ... | yes e = e
  ... | no ne = ⊥-elim (none (i , j , ne))
... | yes (i , j , nz) = record
  { D = corner (g Rd) (D sub)
  ; equivalent = eq-trans (to-moved F)
      (eq-trans (equivalent-≋ (to-C Rd) (shape Rd)) (corner-equivalent (g Rd) (equivalent sub)))
  ; normal = pivot (g Rd) (D sub) (g≢0 Rd) ≋-refl divides-D (normal sub)
  }
  where
  F = front A i j
  nz-moved : ¬ (moved F Fin.zero Fin.zero ≈ 0#)
  nz-moved e = nz (trans (sym (corner-entry F)) e)
  Rd = loop (ℕ.suc (ν (moved F Fin.zero Fin.zero))) (moved F) (NP.n<1+n _) nz-moved
  sub = smith (rest Rd)
  divides-D : ∀ i j → g Rd ∥ D sub i j
  divides-D i j = ∥-cong (certificate (equivalent sub) i j)
    (∥-sandwich _ (left-factor (equivalent sub)) (rest Rd) (right-factor (equivalent sub)) (divides-rest Rd) i j)

------------------------------------------------------------------------
-- Consequences of the Smith form.

open import Data.Fin.Base using (toℕ)

-- Entries off the diagonal vanish.
off-diagonal : ∀ {m n} {A : Matrix m n} → Smith A → ∀ i j → ¬ (toℕ i P.≡ toℕ j) → A i j ≈ 0#
off-diagonal (no-rows A) () j ne
off-diagonal (no-cols A) i () ne
off-diagonal (zeros A z) i j ne = z i j
off-diagonal (pivot d D nz e div s) Fin.zero Fin.zero ne = ⊥-elim (ne P.refl)
off-diagonal (pivot d D nz e div s) Fin.zero (Fin.suc j) ne = e Fin.zero (Fin.suc j)
off-diagonal (pivot d D nz e div s) (Fin.suc i) Fin.zero ne = e (Fin.suc i) Fin.zero
off-diagonal (pivot d D nz e div s) (Fin.suc i) (Fin.suc j) ne =
  trans (e (Fin.suc i) (Fin.suc j)) (off-diagonal s i j (λ eq → ne (P.cong ℕ.suc eq)))

-- Each diagonal entry divides the next: the invariant-factor chain.
chain : ∀ {m n} {A : Matrix (ℕ.suc m) (ℕ.suc n)} → Smith A →
  ∀ (i : Fin m) (j : Fin n) → A Fin.zero Fin.zero ∥ A (Fin.suc i) (Fin.suc j)
chain (zeros A z) i j = ∥-cong (sym (z (Fin.suc i) (Fin.suc j))) ∥-zero
chain (pivot d D nz e div s) i j = ∥-cong (sym (e (Fin.suc i) (Fin.suc j)))
  (∥-mono′ (sym (e Fin.zero Fin.zero)) (div i j))
  where
  ∥-mono′ : ∀ {a a′ b} → a ≈ a′ → a ∥ b → a′ ∥ b
  ∥-mono′ eq (x , f) = x , trans f (*-congʳ eq)
