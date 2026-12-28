{-# OPTIONS --safe --without-K #-}
-- A prime power dividing a product divides it factor by factor: for a prime p = q + 2 and d, d′ ≥ 1,
--   p^k ∣ d·d′  implies  k = k₁ + k₂ with p^k₁ ∣ d and p^k₂ ∣ d′.
-- Proof: k ≤ v_p(d·d′) = v_p(d) + v_p(d′) (`NumberTheory.Valuation.valuation-mul`); take k₁ = min(k, v_p d).
module Arithmetic.PrimePowerSplit where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _^_; _≤_; _∸_; _*_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.PrimeBudget using (base)
import NumberTheory.Valuation as V

private
  split-≤ : ∀ k a b → k ≤ a + b → Σ ℕ λ k₁ → Σ ℕ λ k₂ → (k₁ + k₂ ≡ k) × (k₁ ≤ a) × (k₂ ≤ b)
  split-≤ k a b le with NP.≤-total k a
  ... | inj₁ k≤a = k , 0 , NP.+-identityʳ k , k≤a , ℕ.z≤n
  ... | inj₂ a≤k = a , k ∸ a , NP.m+[n∸m]≡n a≤k , NP.≤-refl , NP.m≤n+o⇒m∸n≤o k a le

prime-power-split : ∀ q → Prime (base q) → (d d′ k : ℕ) .{{_ : NonZero d}} .{{_ : NonZero d′}} →
  base q ^ k ∣ d * d′ →
  Σ ℕ λ k₁ → Σ ℕ λ k₂ → (k₁ + k₂ ≡ k) × (base q ^ k₁ ∣ d) × (base q ^ k₂ ∣ d′)
prime-power-split q pp d d′ k h with split-≤ k (V.valuation q d) (V.valuation q d′)
  (P.subst (k ≤_) (V.valuation-mul q pp d d′)
    (Equivalence.to (V.divides⇔ q (V.factorize q (d * d′) {{NP.m*n≢0 d d′}}) k) h))
... | k₁ , k₂ , eq , l₁ , l₂ = k₁ , k₂ , eq
  , Equivalence.from (V.divides⇔ q (V.factorize q d) k₁) l₁
  , Equivalence.from (V.divides⇔ q (V.factorize q d′) k₂) l₂
