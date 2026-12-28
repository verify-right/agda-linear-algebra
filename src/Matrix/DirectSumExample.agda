{-# OPTIONS --safe --without-K #-}
-- dsum [[1, 2]] [[3], [4]] over ℤ is the 3 × 3 matrix [[1, 2, 0], [0, 0, 3], [0, 0, 4]].
module Matrix.DirectSumExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.DirectSum +-*-commutativeRing using (dsum)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix)

A : Matrix 1 2
A _ zero = + 1
A _ (suc _) = + 2

B : Matrix 2 1
B zero _ = + 3
B (suc _) _ = + 4

top-row : (dsum A B zero zero ≡ + 1) × (dsum A B zero (suc zero) ≡ + 2) × (dsum A B zero (suc (suc zero)) ≡ + 0)
top-row = refl , refl , refl

bottom-rows : (dsum A B (suc zero) (suc (suc zero)) ≡ + 3) × (dsum A B (suc (suc zero)) (suc (suc zero)) ≡ + 4)
  × (dsum A B (suc zero) zero ≡ + 0)
bottom-rows = refl , refl , refl
