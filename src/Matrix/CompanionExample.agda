{-# OPTIONS --safe --without-K #-}
-- f = X³ + 2X² − X + 3 over ℤ: the companion matrix C satisfies f(C) = 0.
module Matrix.CompanionExample where

open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product.Base using (_×_; _,_)

coeff : ℕ → ℤ
coeff 0 = + 3
coeff 1 = - + 1
coeff 2 = + 2
coeff _ = + 0

open import Matrix.Companion +-*-commutativeRing 2 coeff using (C; H; companion-annihilates)

-- C e₀ = e₁, C e₁ = e₂, C e₂ = −(3, −1, 2).
C-column₂ : (C 0F 2F ≡ - + 3) × (C 1F 2F ≡ + 1) × (C 2F 2F ≡ - + 2)
C-column₂ = refl , refl , refl


f-of-C : H 3 0 2F 1F ≡ + 0
f-of-C = refl
