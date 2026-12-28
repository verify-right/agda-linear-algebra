{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₅ the 1 × 1 matrix (2) has nullity 0: no column is enumerated, and the single row pairs with x
-- only through column 0.
module Arithmetic.SparseNullityExample where

open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₂)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FinPrimeField 3 prime5 as F5
open F5 using (reduce; isCommutativeRing; inverse; nontrivial)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (Matrix; module Solve)
open import Arithmetic.SparseNullity isCommutativeRing inverse nontrivial
open import Algebra.Structures using (IsCommutativeRing)
open IsCommutativeRing isCommutativeRing using (+-identityʳ)

H : Matrix 1 1
H zero zero = reduce 2

nullity-H : Solve.nullity H ≡ 0
nullity-H = sparse-nullity H (λ ()) (λ { {()} })
  (λ _ ())
  (λ { zero → inj₂ (zero , (λ ()) , λ x → +-identityʳ _) })
