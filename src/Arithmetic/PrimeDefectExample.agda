{-# OPTIONS --safe --without-K #-}
-- The Smith diagonal (2,3,4) at p = 2: two entries are even, so Tor₁(coker D, 𝔽₂) has order 4 and length 2.
module Arithmetic.PrimeDefectExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (prime[2])
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.PrimeDefect using (defect; torOrder; defect-order)

ds : Vec ℕ 3
ds = 2 ∷ 3 ∷ 4 ∷ []

count : defect 2 prime[2] ds ≡ 2
count = refl

order : torOrder 2 prime[2] ds ≡ 4
order = refl

-- and the general identity specialises to 4 ≡ 2²
check : torOrder 2 prime[2] ds ≡ 4
check = defect-order 2 prime[2] ds
