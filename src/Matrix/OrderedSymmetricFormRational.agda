{-# OPTIONS --safe --without-K #-}
-- ℚ is a discrete ordered field in the sense of
-- `Matrix.OrderedSymmetricForm.DiscreteOrderedField`, with the order of
-- `Probability.Rational`.
module Matrix.OrderedSymmetricFormRational where

open import Data.Product.Base using (_,_; ∃)
open import Data.Rational.Base
open import Data.Rational.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Probability.Rational using (ordered)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)

private
  inverse : ∀ a → a ≢ 0ℚ → ∃ λ b → a * b ≡ 1ℚ
  inverse a a≢0 = 1/ a , *-inverseʳ a
    where instance _ = ≢-nonZero a≢0

ℚ-field : DiscreteOrderedField
ℚ-field = record
  { Carrier = ℚ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℚ ; 1# = 1ℚ
  ; isCommutativeRing = +-*-isCommutativeRing
  ; ordered = ordered
  ; ≤-antisym = ≤-antisym
  ; ≤-total = ≤-total
  ; _≟_ = _≟_
  ; 1≢0 = λ ()
  ; inverse = inverse
  }
