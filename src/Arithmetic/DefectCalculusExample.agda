{-# OPTIONS --safe --without-K #-}
-- Additive instance: morphisms are natural numbers composed by addition, δ = id, corrections 0.
module Arithmetic.DefectCalculusExample where

open import Data.Unit.Base using (⊤; tt)
open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DefectCalculus

additive : DefectCalculus ⊤ (λ _ _ → ℕ)
additive = record { _∘_ = _+_ ; δ = λ n → n ; corr = λ _ _ → 0 ; exact = λ g f → N.+-identityʳ (g + f) }

open DefectCalculus additive

-- the cocycle condition holds with all corrections 0
cocycle-example : corr 2 (3 ∘ 4) + corr 3 4 ≡ corr (2 ∘ 3) 4 + corr 2 3
cocycle-example = refl
