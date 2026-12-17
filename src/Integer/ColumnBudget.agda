{-# OPTIONS --safe --without-K #-}
module Integer.ColumnBudget where

open import Data.Fin.Base using (Fin; _<_)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-mul; det-cong; ∏; det-column-scale)
open import Matrix.Determinant.Triangular Z.+-*-commutativeRing using (unitriangular)

columns : ∀ {n} (B : Matrix n n) (d : Fin n → ℤ) →
  (∀ i j → d j ∣ B i j) → ∏ d ∣ det B
columns B d h = divides (det Q)
  (trans (det-cong (λ i j → _∣_.equality (h i j))) (det-column-scale d Q))
  where
  Q = λ i j → _∣_.quotient (h i j)

change : ∀ {n} (A U : Matrix n n) →
  (∀ i j → j < i → U i j ≡ + 0) → (∀ i → U i i ≡ + 1) →
  det A ≡ det (A · U)
change A U lo hi = sym (trans (det-mul A U)
  (trans (cong (det A *_) (unitriangular U lo hi)) (Z.*-identityʳ _)))
