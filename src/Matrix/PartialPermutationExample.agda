{-# OPTIONS --safe --without-K #-}
-- The 3 × 2 matrix with ones at (2,0) and (0,1) over ℤ is a partial permutation matrix of rank 2:
-- its minor on rows (2,0) and columns (0,1) is 1, and every 3-minor vanishes.
module Matrix.PartialPermutationExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Matrix.PartialPermutation +-*-commutativeRing

M : Matrix 3 2
M (suc (suc zero)) zero = + 1
M zero (suc zero) = + 1
M _ _ = + 0

ι : Fin 2 → Fin 3
ι zero = suc (suc zero)
ι (suc zero) = zero

κ : Fin 2 → Fin 2
κ a = a

pp : PP M 2
pp = record
  { ι = ι ; κ = κ
  ; ι-inj = λ { {zero} {zero} _ → refl ; {zero} {suc zero} () ; {suc zero} {zero} () ; {suc zero} {suc zero} _ → refl }
  ; κ-inj = λ e → e
  ; hit = λ { zero → refl ; (suc zero) → refl }
  ; miss = λ { zero zero _ → refl ; zero (suc zero) h → ⊥-elim (h (suc zero) refl refl)
             ; (suc zero) zero _ → refl ; (suc zero) (suc zero) _ → refl
             ; (suc (suc zero)) zero h → ⊥-elim (h zero refl refl) ; (suc (suc zero)) (suc zero) _ → refl }
  }

leading : det (λ a b → M (ι a) (κ b)) ≡ + 1
leading = pp-leading pp

-- Any three rows of M: two coincide or one is zero.
vanishing : (i : Fin 3 → Fin 3) (j : Fin 3 → Fin 2) → det (λ a b → M (i a) (j b)) ≡ + 0
vanishing = pp-vanishing pp
