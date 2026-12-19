{-# OPTIONS --safe --without-K #-}
-- Smith normal form over the chain ring ℤ/8, by `Algebra.ChainSmith`.
--
-- The ideals of ℤ/8 form the chain 0 ⊂ (4) ⊂ (2) ⊂ (1). `total` and zero-testing are decided by exhaustive
-- search on the 8 elements. The matrix [[2, 4], [6, 2]] has minimal entry 2 (valuation 1); the Smith form
-- is diag(2, 2) over ℤ/8 up to units, and the computed pivot is checked by evaluation.
module Algebra.ChainSmithExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (from-yes; Dec; yes; no; _⊎?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

Z8 : CommutativeRing _ _
Z8 = ring (modular 7) (from-yes (laws? (modular 7)))

open CommutativeRing Z8 using (Carrier; _≈_; _*_; 0#)

zero?₈ : ∀ x → Dec (x ≈ 0#)
zero?₈ x = x ≟ 0#

total₈ : ∀ a b → (∃ λ x → b ≈ a * x) ⊎ (∃ λ x → a ≈ b * x)
total₈ = from-yes (all? (λ a → all? (λ b → any? (λ x → b ≟ a * x) ⊎? any? (λ x → a ≟ b * x)))) |> unpack
  where
  open import Function.Base using (_|>_)
  unpack : (∀ a → ∀ b → _) → ∀ a b → _
  unpack h a b = h a b

open import Algebra.ChainSmith Z8 zero?₈ total₈
open import Algebra.SmithShape Z8 using (Result)
open import Matrix.Base (CommutativeRing.semiring Z8)

open import Data.Fin using (#_)

A : Matrix 2 2
A zero zero = # 2
A zero (suc zero) = # 4
A (suc zero) zero = # 6
A (suc zero) (suc zero) = # 2

-- the first pivot is a minimal entry of A: 2 divides 4, 6 and 2
first-pivot : Result.D (smith A) zero zero ≡ # 2
first-pivot = refl

-- the off-diagonal entry vanishes
off : Result.D (smith A) zero (suc zero) ≡ # 0
off = refl
