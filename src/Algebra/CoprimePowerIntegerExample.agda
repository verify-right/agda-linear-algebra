{-# OPTIONS --safe --without-K #-}
-- 8 · 27 = 6³ with gcd(8, 27) = 1: the extracted cube roots are 2 and 3.
module Algebra.CoprimePowerIntegerExample where

open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.CoprimePowerInteger
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Algebra.CoprimePower +-*-commutativeRing using (Coprime)

-- (−10)·8 + 3·27 = 1.
cop : Coprime (+ 8) (+ 27)
cop = - + 10 , + 3 , refl

roots : proj₁ (proj₁ (integer-coprime-odd-power (+ 8) (+ 27) (+ 6) 1 cop refl)) ≡ + 2
roots = refl

roots′ : proj₁ (proj₂ (integer-coprime-odd-power (+ 8) (+ 27) (+ 6) 1 cop refl)) ≡ + 3
roots′ = refl
