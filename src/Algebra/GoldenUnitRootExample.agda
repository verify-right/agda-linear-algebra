{-# OPTIONS --safe --without-K #-}
-- φ⁵ = 3 + 5φ has norm −1 and 5 ∣ 5, so it is a fifth power (of φ);
-- the descent finds a root r with (3 + 5φ) = r⁵ without listing units.
module Algebra.GoldenUnitRootExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
open import Data.Product.Base using (_,_; Σ)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.GoldenInteger using (G)
open import Algebra.GoldenUnitRoot

root-of-φ⁵ : Root (+ 3 , + 5)
root-of-φ⁵ = unit-root (+ 3 , + 5) (inj₂ refl) (+ 1 , refl)

-- ψ⁵ = −8 + 5φ is also a unit with 5 ∣ im.
root-of-ψ⁵ : Root (-[1+ 7 ] , + 5)
root-of-ψ⁵ = unit-root (-[1+ 7 ] , + 5) (inj₂ refl) (+ 1 , refl)

pow5-check : pow5 (+ 0 , + 1) ≡ (+ 3 , + 5)
pow5-check = refl
