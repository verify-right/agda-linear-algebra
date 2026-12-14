{-# OPTIONS --safe --without-K #-}
-- Computation of the local action on a 2×2 tensor over ℕ: the matrix
-- [[0,1],[1,0]] on the first leg swaps the two rows.
module Tensor.FiniteExample where

open import Data.Nat.Base using (_+_; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (zero; suc; toℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring

-- T(a,b) = 2a + b + 1 on shape [2,2]
T : Tensor (2 ∷ 2 ∷ [])
T (a , b , tt) = 2 * toℕ a + toℕ b + 1

swap : Matrix 2 2
swap zero zero = 0
swap zero (suc zero) = 1
swap (suc zero) zero = 1
swap (suc zero) (suc zero) = 0

S : Maps (2 ∷ 2 ∷ []) (2 ∷ 2 ∷ [])
S = swap ∷ I ∷ []

row-swap : act S T (zero , zero , tt) ≡ T (suc zero , zero , tt)
row-swap = refl
