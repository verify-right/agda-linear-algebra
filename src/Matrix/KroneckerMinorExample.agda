{-# OPTIONS --safe --without-K #-}
-- A product minor of A ⊗ B, evaluated.
--   A = [[1,2,3],[4,5,6],[7,8,10]], rows i = (0,2), columns j = (1,2): the minor [[2,3],[8,10]] has det −4.
--   B = [[1,3],[2,5]], selected whole (k = l = id, written k): det B = −1.
-- The 4 × 4 minor of the 6 × 6 matrix A ⊗ B on rows i ⊠ k and columns j ⊠ k has determinant (−4)² · (−1)² = 16
-- (`Matrix.KroneckerMinor.det-minor-⊗`). Its entry at row (1 , 0) and column (0 , 1) is A 2 1 · B 0 1 = 8 · 3.
module Matrix.KroneckerMinorExample where

open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Integer.Base using (ℤ; +_; -_)
import Data.Integer.Properties as ZP
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (_⊗_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.KroneckerMinor ZP.+-*-commutativeRing using (_⊠_)

A : Matrix 3 3
A zero zero = + 1
A zero (suc zero) = + 2
A zero (suc (suc zero)) = + 3
A (suc zero) zero = + 4
A (suc zero) (suc zero) = + 5
A (suc zero) (suc (suc zero)) = + 6
A (suc (suc zero)) zero = + 7
A (suc (suc zero)) (suc zero) = + 8
A (suc (suc zero)) (suc (suc zero)) = + 10

B : Matrix 2 2
B zero zero = + 1
B zero (suc zero) = + 3
B (suc zero) zero = + 2
B (suc zero) (suc zero) = + 5

i j : Fin 2 → Fin 3
i zero = zero
i (suc _) = suc (suc zero)
j zero = suc zero
j (suc _) = suc (suc zero)

k : Fin 2 → Fin 2
k = id

product-minor : Matrix 4 4
product-minor x y = (A ⊗ B) ((i ⊠ k) x) ((j ⊠ k) y)

det-A-minor : det (λ a b → A (i a) (j b)) ≡ - + 4
det-A-minor = refl

det-B : det B ≡ - + 1
det-B = refl

det-product-minor : det product-minor ≡ + 16
det-product-minor = refl

-- The index (a , c) of a 2 × 2 product.
pt : Fin 2 → Fin 2 → Fin 4
pt = combine

entry-example : product-minor (pt (suc zero) zero) (pt zero (suc zero)) ≡ + 24
entry-example = refl
