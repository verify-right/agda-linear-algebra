{-# OPTIONS --safe --without-K #-}
-- ℤ[φ], φ² = φ + 1 (A = B = 1): norms, products, trace and discriminant by computation.
module Algebra.QuadraticAlgebraExample where

open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.QuadraticAlgebra +-*-commutativeRing (+ 1) (+ 1)
open import Algebra.FiniteFree +-*-commutativeRing using (trace; norm)

-- N(2 + 3φ) = 4 + 6 − 9 = 1: 2 + 3φ is a unit (φ⁴ = 2 + 3φ).
norm-unit : norm table (quad (+ 2) (+ 3)) ≡ + 1
norm-unit = refl

-- (2 + 3φ)(1 + φ) = 5 + 8φ.
product : (quad (+ 2) (+ 3) ⊙ quad (+ 1) (+ 1)) zero ≡ + 5
product = refl

product′ : (quad (+ 2) (+ 3) ⊙ quad (+ 1) (+ 1)) (suc zero) ≡ + 8
product′ = refl

-- Tr(2 + 3φ) = 2·2 + 3 = 7.
trace-example : trace table (quad (+ 2) (+ 3)) ≡ + 7
trace-example = refl

-- Discriminant of ℤ[φ] is A² + 4B = 5.
disc-five : disc ≡ + 5
disc-five = refl

-- N(conj z) = N(z).
conj-norm : norm table (conj (quad (+ 2) (+ 3))) ≡ + 1
conj-norm = refl

-- Change of basis (1, φ) ↦ (1, 2φ): P = diag(1, 2), disc = det(P)² · 5 = 20.
open import Algebra.FiniteFree.Discriminant +-*-commutativeRing using (gram-of)
open import Matrix.Determinant +-*-commutativeRing using (det)

scale-basis : Fin 2 → Fin 2 → ℤ
scale-basis zero zero = + 1
scale-basis (suc zero) (suc zero) = + 2
scale-basis _ _ = + 0

disc-scaled : det (gram-of table scale-basis) ≡ + 20
disc-scaled = refl
