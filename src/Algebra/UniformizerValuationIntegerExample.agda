{-# OPTIONS --safe --without-K #-}
-- v₂(12) = 2 and v₃(12) = 1, computed by repeated exact division.
open import Data.Integer.Base using (+_; +0)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.UniformizerValuationInteger as Z
module Algebra.UniformizerValuationIntegerExample where

private
  pr2 = toWitness {a? = prime? 2} _
  pr3 = toWitness {a? = prime? 3} _

import Data.Integer.Properties as ℤP
open import Algebra.UniformizerValuation ℤP.+-*-commutativeRing using (valuation)

v₂-12 : valuation (Z.ℤ-uniformizer 0 pr2) (+ 12) (λ ()) ≡ 2
v₂-12 = refl

v₃-12 : valuation (Z.ℤ-uniformizer 1 pr3) (+ 12) (λ ()) ≡ 1
v₃-12 = refl
