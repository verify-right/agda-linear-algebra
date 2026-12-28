{-# OPTIONS --safe --without-K #-}
-- A = (2 3), B = (4 6), w = (1, 1) over ℤ, so A diag(x) Bᵗ = 8·x₀ + 18·x₁ (a 1×1 matrix, j = 1).
-- The coefficients of x₀, x₁ are c(0) = 8 and c(1) = 18, with Bézout gcd 2 = −2·8 + 1·18; `divides-minor` then shows
-- that 2 divides the entry for every x (here x = (5, 7): 8·5 + 18·7 = 166 = 2·83).
module Arithmetic.SymbolicMinorContentExample where

open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Determinant.Sign +-*-commutativeRing using (Increasing)
open import Arithmetic.SymbolicMinorContent +-*-commutativeRing
open import Arithmetic.PairedContent +-*-commutativeRing using (weighted; _∣_)
open import Matrix.Compound +-*-commutativeRing using (minor; Word)

A B : Fin 1 → Fin 2 → ℤ
A _ 0F = + 2
A _ 1F = + 3
B _ 0F = + 4
B _ 1F = + 6

w x : Fin 2 → ℤ
w _ = + 1
x 0F = + 5
x 1F = + 7

row : Word 1 1
row = 0F ∷ []

-- Coefficients of x₀ and x₁.
_ : coef A B w row row (0F ∷ []) ≡ + 8
_ = refl
_ : coef A B w row row (1F ∷ []) ≡ + 18
_ = refl

-- The specialization at x = (5,7).
_ : minor (weighted A B (λ e → w e * x e)) row row ≡ + 166
_ = refl

-- 2 divides every coefficient, hence the specialization.
two-divides : ∀ K → Increasing 0 K → (+ 2) ∣ coef A B w row row K
two-divides (0F ∷ []) _ = + 4 , refl
two-divides (1F ∷ []) _ = + 9 , refl

_ : (+ 2) ∣ minor (weighted A B (λ e → w e * x e)) row row
_ = divides-minor A B w x row row (+ 2) two-divides
