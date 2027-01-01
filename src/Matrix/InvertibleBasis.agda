{-# OPTIONS --safe --without-K #-}
-- The rows of an invertible square matrix are a basis of the row vectors.
--
-- For M ∈ R^{n×n} invertible over a commutative ring R, every row vector w is the combination
-- (w·M⁻¹)·M of the rows of M (`spans`), and the coefficients are unique (`unique`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII §1 (bases and invertible matrices).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.InvertibleBasis {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ)
open CommutativeRing R using (semiring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityʳ)
open import Matrix.Equivalence R using (Invertible; inverse; left; right)

module _ {n : ℕ} {M : Matrix n n} (u : Invertible M) where
  spans : (w : Matrix 1 n) → ((w · inverse u) · M) ≋ w
  spans w = ≋-trans (·-assoc w (inverse u) M) (≋-trans (·-cong (≋-refl {A = w}) (left u)) (·-identityʳ w))

  unique : (a b : Matrix 1 n) → (a · M) ≋ (b · M) → a ≋ b
  unique a b e = ≋-trans (≋-sym (back a)) (≋-trans (·-cong e (≋-refl {A = inverse u})) (back b))
    where
    back : ∀ v → ((v · M) · inverse u) ≋ v
    back v = ≋-trans (·-assoc v M (inverse u)) (≋-trans (·-cong (≋-refl {A = v}) (right u)) (·-identityʳ v))
