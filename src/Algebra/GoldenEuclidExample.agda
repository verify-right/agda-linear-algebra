{-# OPTIONS --safe --without-K #-}
-- Division and gcd in ℤ[φ] by computation.
module Algebra.GoldenEuclidExample where

open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.GoldenInteger
open import Algebra.GoldenEuclid
open import Algebra.CoprimePower ring using (GCD)

-- 5 = (2 + φ)(3 − φ), N(2 + φ) = 5: the gcd of 5 and 2 + φ is 2 + φ.
gcd-five : GCD.g (golden-gcd (+ 5 , + 0) (+ 2 , + 1)) ≡ (+ 2 , + 1)
gcd-five = refl

-- N(1 + 2φ) = −1, so 1 + 2φ is a unit and the remainder of 7 + 3φ is 0.
div-example : N (proj₁ (proj₂ (divide (+ 7 , + 3) (+ 1 , + 2) (λ ())))) ≡ + 0
div-example = refl
