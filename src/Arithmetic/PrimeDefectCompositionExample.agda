{-# OPTIONS --safe --without-K #-}
-- At p = 2: a = (2,3,4), b = (2,2,3). a ⊙ b = (4,6,12) has defect 3; d a = 2, d b = 2, shared = 1, and 3 + 1 ≡ 2 + 2.
module Arithmetic.PrimeDefectCompositionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (prime[2])
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.PrimeDefect using (defect)
open import Arithmetic.PrimeDefectComposition 2 prime[2]

a b : Vec ℕ 3
a = 2 ∷ 3 ∷ 4 ∷ []
b = 2 ∷ 2 ∷ 3 ∷ []

product-defect : defect 2 prime[2] (a ⊙ b) ≡ 3
product-defect = refl

shared-count : shared a b ≡ 1
shared-count = refl
