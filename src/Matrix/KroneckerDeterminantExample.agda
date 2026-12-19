{-# OPTIONS --safe --without-K #-}
-- det (A ⊗ B) = det A² · det B² for two 2 × 2 integer matrices, by evaluation.
--   A = [[1,2],[3,4]] with det A = −2,   B = [[0,1],[1,0]] with det B = −1,
-- so the 4 × 4 Kronecker product has determinant 4.
module Matrix.KroneckerDeterminantExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (_⊗_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)

A B : Matrix 2 2
A zero zero = + 1
A zero (suc zero) = + 2
A (suc zero) zero = + 3
A (suc zero) (suc zero) = + 4
B zero zero = + 0
B zero (suc zero) = + 1
B (suc zero) zero = + 1
B (suc zero) (suc zero) = + 0

det-A : det A ≡ - + 2
det-A = refl

det-B : det B ≡ - + 1
det-B = refl

det-kronecker : det (A ⊗ B) ≡ + 4
det-kronecker = refl
