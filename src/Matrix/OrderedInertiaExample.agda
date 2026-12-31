{-# OPTIONS --safe --without-K #-}
-- Subspace bounds and invariance under congruence for [[0,1],[1,0]] over ℚ,
-- whose inertia is (1, 1, 0).
module Matrix.OrderedInertiaExample where

open import Data.Nat.Base using (_≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_) renaming (_≤_ to _≤ᵠ_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.LDLDecisionExample using (B; B-sym)
open import Matrix.SignedLDL using (signed)
open import Matrix.SignedLDLInertia using (inertia)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Matrix.DiagonalForm using (bil; form)
open import Matrix.OrderedSymmetricForm using (module Facts)
open Facts ℚ-field using (_<_)
open import Matrix.OrderedInertiaSubspace ℚ-field

_ : inertia B B-sym ≡ (1 , 1 , 0)
_ = refl

-- B is not positive definite on any two-dimensional subspace.
no-positive-plane : (V : Fin 2 → Fin 2 → ℚ) → PositiveDefiniteOn B V → 2 ≤ 1
no-positive-plane = positive-definite-bound (signed B B-sym)

-- Hence the reverse Cauchy–Schwarz inequality, with 0 < Q x in the order of
-- `Matrix.OrderedSymmetricForm.Facts`.
reverse : ∀ x y → 0ℚ < form B x → form B x * form B y ≤ᵠ bil B x y * bil B x y
reverse = inertia-one-positive-reverse B-sym (signed B B-sym) (s≤s z≤n)
