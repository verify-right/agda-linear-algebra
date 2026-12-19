{-# OPTIONS --safe --without-K #-}
-- Smith normal form over a chain ring: a commutative ring in which, for any a and b, one divides the other.
--
-- Examples: ℤ/pⁿ and F_q[t]/(tⁿ) (quotients of discrete valuation rings), where divisibility is comparison
-- of valuations. Input: decidable equality to 0 and `total : a ∥ b or b ∥ a`.
-- Algorithm. In a finite nonempty matrix some entry p divides every entry (`min-mat`: a minimum of a finite
-- family under the total preorder ∥); if the matrix is not zero, p ≠ 0, because 0 ∥ x forces x = 0. Move p to the
-- corner (`front`), then clear its row and column by elementary operations. This changes the interior only by
-- multiples of entries that p divides, so p divides the whole interior (`reduce`), and the algorithm recurses on
-- the interior. No gcd and no measure are needed, and recursion is on the matrix size.
-- The result is `Algebra.SmithShape.Smith`: diagonal, with each pivot dividing all later entries. Over a chain
-- ring the pivots are unique up to associates only after the usual care about zero divisors, which this module
-- does not address; it proves existence.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7 (modules over principal rings) for the
-- elementary-divisor form; W. Brown, Matrices over Commutative Rings, Ch. III, for matrices over local principal
-- ideal rings.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?)
module Algebra.ChainSmith {c ℓ} (R : CommutativeRing c ℓ) (open CommutativeRing R hiding (zero))
  (zero? : ∀ x → Dec (x ≈ 0#))
  (total : ∀ a b → (∃ λ x → b ≈ a * x) ⊎ (∃ λ x → a ≈ b * x))
  where

open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (any?)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.Equivalence R
open import Matrix.Corner R
open import Algebra.SmithShape R

------------------------------------------------------------------------
-- A minimal entry: one that divides all the others.

min-vec : ∀ {N} (f : Fin (ℕ.suc N) → Carrier) → ∃ λ i → ∀ j → f i ∥ f j
min-vec {ℕ.zero} f = Fin.zero , λ { Fin.zero → ∥-refl }
min-vec {ℕ.suc N} f with min-vec (λ i → f (Fin.suc i))
... | i , h with total (f Fin.zero) (f (Fin.suc i))
...   | inj₁ d = Fin.zero , λ { Fin.zero → ∥-refl ; (Fin.suc j) → ∥-trans d (h j) }
...   | inj₂ d = Fin.suc i , λ { Fin.zero → d ; (Fin.suc j) → h j }

min-mat : ∀ {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) → ∃ λ i → ∃ λ j → ∀ k l → B i j ∥ B k l
min-mat {m} {n} B with min-vec (λ i → B i (proj₁ (min-vec (B i))))
... | i , h = i , proj₁ (min-vec (B i)) , λ k l →
  ∥-trans (h k) (proj₂ (min-vec (B k)) l)


------------------------------------------------------------------------
-- One pivot step when the corner divides every entry.

reduce : ∀ {m n} (B : Matrix (ℕ.suc m) (ℕ.suc n)) → ¬ (B Fin.zero Fin.zero ≈ 0#) →
         (∀ k l → B Fin.zero Fin.zero ∥ B k l) → Reduced B
reduce B nz all-div = record
  { C = S₂ ; to-C = to-S₂ ; g = p ; g≢0 = nz ; rest = rest₀ ; shape = shape₀
  ; divides-rest = λ i j → ∥-cong (certificate to-S₂ (Fin.suc i) (Fin.suc j))
      (∥-sandwich p (left-factor to-S₂) B (right-factor to-S₂) all-div (Fin.suc i) (Fin.suc j)) }
  where
  p = B Fin.zero Fin.zero
  col-div = λ i → all-div (Fin.suc i) Fin.zero
  row-div = λ j → all-div Fin.zero (Fin.suc j)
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
... | yes (i₀ , j₀ , nz₀) = record
  { D = corner (g Rd) (D sub)
  ; equivalent = eq-trans (to-moved F)
      (eq-trans (equivalent-≋ (to-C Rd) (shape Rd)) (corner-equivalent (g Rd) (equivalent sub)))
  ; normal = pivot (g Rd) (D sub) (g≢0 Rd) ≋-refl divides-D (normal sub)
  }
  where
  m₀ = min-mat A
  i = proj₁ m₀
  j = proj₁ (proj₂ m₀)
  h : ∀ k l → A i j ∥ A k l
  h = proj₂ (proj₂ m₀)
  -- the minimal entry is nonzero because it divides a nonzero entry
  nz : ¬ (A i j ≈ 0#)
  nz e = nz₀ (let (x , f) = h i₀ j₀ in trans f (trans (*-congʳ e) (zeroˡ x)))
  F = front A i j
  nz-moved : ¬ (moved F Fin.zero Fin.zero ≈ 0#)
  nz-moved e = nz (trans (sym (corner-entry F)) e)
  moved-div : ∀ k l → moved F Fin.zero Fin.zero ∥ moved F k l
  moved-div k l = ∥-cong (certificate (to-moved F) k l)
    (∥-sandwich _ (left-factor (to-moved F)) A (right-factor (to-moved F))
       (λ k′ l′ → ∥-mono (sym (corner-entry F)) (h k′ l′)) k l)
  Rd = reduce (moved F) nz-moved moved-div
  sub = smith (rest Rd)
  divides-D : ∀ i j → g Rd ∥ D sub i j
  divides-D i j = ∥-cong (certificate (equivalent sub) i j)
    (∥-sandwich _ (left-factor (equivalent sub)) (rest Rd) (right-factor (equivalent sub)) (divides-rest Rd) i j)
