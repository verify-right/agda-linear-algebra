{-# OPTIONS --safe --without-K #-}
-- Extra conditions on a Euclidean measure, needed for Smith normal form
-- beyond the extended Euclidean algorithm.
--   * `ν-cong`: ν respects the ring equality.
--   * `ν-mul`: ν a ≤ ν (a·b) for nonzero a, b — the measure does not shrink
--     under multiplication. It makes divisibility decidable (`EuclideanSmith.div?`).
--   * `strict`: a proper divisor has strictly smaller measure. It is what
--     makes the Bézout pivot loop terminate.
-- The absolute value on ℤ and the degree on F[X] satisfy all three.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. II, §5 (Euclidean rings);
--   the conditions are those used in the classical Smith algorithm.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
module Algebra.EuclideanMeasure {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) where

open CommutativeRing R
open Algebra.EuclideanDomain.Euclidean E using (ν)
open import Data.Nat.Base using (_<_; _≤_)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
import Level

-- b divides a.
Divides : Carrier → Carrier → Set _
Divides b a = ∃ λ x → a ≈ b * x

record Measure : Set (c Level.⊔ ℓ) where
  field
    ν-cong : ∀ {a b} → a ≈ b → ν a P.≡ ν b
    ν-mul : ∀ a b → ¬ (a ≈ 0#) → ¬ (b ≈ 0#) → ν a ≤ ν (a * b)
    strict : ∀ {a b} → ¬ (a ≈ 0#) → Divides b a → ¬ (Divides a b) → ν b < ν a
open Measure public
