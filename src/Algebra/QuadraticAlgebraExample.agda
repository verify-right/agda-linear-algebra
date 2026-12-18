{-# OPTIONS --safe --without-K #-}
-- ℤ[φ], φ² = φ + 1 (A = B = 1): norms, products, trace and discriminant by computation.
module Algebra.QuadraticAlgebraExample where

open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (zero; suc)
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
