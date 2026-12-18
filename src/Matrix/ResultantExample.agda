{-# OPTIONS --safe --without-K #-}
-- Res(X² − 1, p) over ℤ: the product of p over the roots ±1 of X² − 1.
module Matrix.ResultantExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

coeff : ℕ → ℤ
coeff 0 = -[1+ 0 ]
coeff _ = + 0

open import Matrix.Resultant ZP.+-*-isCommutativeRing 1 coeff using (res; monic; res-mul)

-- p = X − 2: (1 − 2)(−1 − 2) = 3.
res-X-2 : res (-[1+ 1 ] ∷ + 1 ∷ []) ≡ + 3
res-X-2 = refl

-- p = X − 1 shares the root 1 with X² − 1.
res-X-1 : res (-[1+ 0 ] ∷ + 1 ∷ []) ≡ + 0
res-X-1 = refl

-- p = X + 3: (1 + 3)(−1 + 3) = 8.
res-X+3 : res (+ 3 ∷ + 1 ∷ []) ≡ + 8
res-X+3 = refl
