{-# OPTIONS --safe --without-K #-}
-- Compound matrices over ℤ, evaluated by computation.
-- A = [[1,2],[3,4],[5,6]] (3 × 2). det(AᵀA) = 35·56 − 44² = 24 equals the sum
-- of the squared 2 × 2 minors −2, −4, −2 of A (Gram identity,
-- `Matrix.Compound.gram-determinant`).
module Matrix.CompoundExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; _∷_; []; allFin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Compound +-*-commutativeRing
open CommutativeRing +-*-commutativeRing using (_*_)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix; _·_)

A : Matrix 3 2
A zero zero = + 1
A zero (suc zero) = + 2
A (suc zero) zero = + 3
A (suc zero) (suc zero) = + 4
A (suc (suc zero)) zero = + 5
A (suc (suc zero)) (suc zero) = + 6

Aᵀ : Matrix 2 3
Aᵀ a i = A i a

gram : det (Aᵀ · A) ≡ + 24
gram = refl

gram-minors : Σinc (λ K → minor A K (allFin 2) * minor A K (allFin 2)) ≡ + 24
gram-minors = refl

-- The minor on rows 0, 2 and columns 0, 1 is 1·6 − 2·5 = −4.
minor-02 : minor A (zero ∷ suc (suc zero) ∷ []) (zero ∷ suc zero ∷ []) ≡ -[1+ 3 ]
minor-02 = refl

-- Cauchy–Binet for the 2 × 2 product Aᵀ·A: det = 24 is the sum over the
-- unique 2-element subset of Fin 2.
gram-cb : minor (Aᵀ · A) (allFin 2) (allFin 2) ≡ + 24
gram-cb = refl
