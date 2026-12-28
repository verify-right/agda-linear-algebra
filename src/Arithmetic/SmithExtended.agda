{-# OPTIONS --safe --without-K #-}

-- Integer.SmithPrefix.factor extends the diagonal with zeros. Applying
-- v∞ gives the ordinary increasing p-adic profile followed by infinities.
-- For example, diag(1,p,0) has profile 0,1,∞ and prefix sums 0,0,1,∞.
open import Data.Nat.Base using (ℕ)
module Arithmetic.SmithExtended (q : ℕ) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (zero; suc; _≤_; s≤s)
open import Data.Unit.Base using (tt)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot)
open import Integer.SmithPrefix using (factor)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import NumberTheory.IntegerValuation q using (ℕ∞; v∞; v∞-nonzero; v∞-zero; _≤∞_; _+∞_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst₂)
open import Arithmetic.SmithPAdic q using (profile; profile-increasing)

private
  variable
    m n : ℕ
    A : Matrix m n

profile∞ : Smith A → ℕ → ℕ∞
profile∞ s i = v∞ (+ factor s i)

-- The finite list records precisely the nonzero invariant factors.
pad : List ℕ → ℕ → ℕ∞
pad []       _       = nothing
pad (x ∷ xs) zero    = just x
pad (x ∷ xs) (suc i) = pad xs i

profile∞-agrees : ∀ (s : Smith A) i → profile∞ s i ≡ pad (profile s) i
profile∞-agrees (no-rows _) i = v∞-zero
profile∞-agrees (no-cols _) i = v∞-zero
profile∞-agrees (zeros _ _) i = v∞-zero
profile∞-agrees (pivot d _ _ _ s) zero = v∞-nonzero (+ suc d)
profile∞-agrees (pivot d _ _ _ s) (suc i) = profile∞-agrees s i

profile∞-beyond : ∀ (s : Smith A) i → length (profile s) ≤ i → profile∞ s i ≡ nothing
profile∞-beyond s i h = trans (profile∞-agrees s i) (beyond (profile s) i h)
  where
  open import Relation.Binary.PropositionalEquality using (trans)
  beyond : ∀ xs j → length xs ≤ j → pad xs j ≡ nothing
  beyond [] _ _ = refl
  beyond (_ ∷ xs) (suc j) (s≤s p) = beyond xs j p

profile∞-increasing : ∀ (s : Smith A) i → profile∞ s i ≤∞ profile∞ s (suc i)
profile∞-increasing s i =
  subst₂ _≤∞_ (sym (profile∞-agrees s i)) (sym (profile∞-agrees s (suc i)))
    (step (profile-increasing s) i)
  where
  step : ∀ {xs} → Linked _≤_ xs → ∀ j → pad xs j ≤∞ pad xs (suc j)
  step [] _ = tt
  step [-] zero = tt
  step [-] (suc _) = tt
  step (p ∷ ps) zero = p
  step (p ∷ ps) (suc j) = step ps j

-- Count from the smallest invariant factor. No subtraction is needed.
sum∞ : (ℕ → ℕ∞) → ℕ → ℕ∞
sum∞ f zero = just 0
sum∞ f (suc k) = f 0 +∞ sum∞ (λ i → f (suc i)) k

prefix∞ : Smith A → ℕ → ℕ∞
prefix∞ s = sum∞ (profile∞ s)
