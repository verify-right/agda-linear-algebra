{-# OPTIONS --safe --without-K #-}
-- Products over Fin m of natural numbers, and the product bound for rate comparison.
--
-- Problem.  Let X_i, y, L_i, q_i be naturals (i < m) with the rate comparison
-- X_i ≤ y^{L_i}  (X_i^{1/L_i} ≤ y), y ≥ 1, and Σ_i L_i·q_i ≤ n.  Then
--     ∏_i X_i^{q_i} ≤ yⁿ.
-- Proof.  X_i^{q_i} ≤ (y^{L_i})^{q_i} = y^{L_i·q_i}; the product of these is y^{Σ L_i·q_i}
-- (the exponential turns a sum into a product); and y ≥ 1 makes t ↦ y^t monotone.
-- Only the semiring ℕ is used; there are no roots or limits.
--
-- Results: `∏-mono`, `∏-*`, `∏-pow`, and `product-bound` (the statement above) and
-- `product-bound-const`, which multiplies each factor by a constant overhead c_i and gives
-- ∏ X_i^{q_i}·c_i ≤ (∏ c_i)·yⁿ.
module Arithmetic.FinProductPower where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; >-nonZero)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; zero; suc)
open import Function.Base using (_∘_)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (interchange)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

∏ : ∀ {m} → (Fin m → ℕ) → ℕ
∏ {zero}  g = 1
∏ {suc m} g = g zero * ∏ (g ∘ suc)

Σ′ : ∀ {m} → (Fin m → ℕ) → ℕ
Σ′ {zero}  g = 0
Σ′ {suc m} g = g zero + Σ′ (g ∘ suc)

∏-mono : ∀ {m} {f g : Fin m → ℕ} → (∀ i → f i ≤ g i) → ∏ f ≤ ∏ g
∏-mono {zero}  h = ≤-refl
∏-mono {suc m} h = *-mono-≤ (h zero) (∏-mono (h ∘ suc))

∏-* : ∀ {m} (f g : Fin m → ℕ) → ∏ (λ i → f i * g i) ≡ ∏ f * ∏ g
∏-* {zero}  f g = refl
∏-* {suc m} f g = trans (cong (f zero * g zero *_) (∏-* (f ∘ suc) (g ∘ suc)))
  (interchange (f zero) (g zero) (∏ (f ∘ suc)) (∏ (g ∘ suc)))

∏-pow : ∀ {m} (y : ℕ) (e : Fin m → ℕ) → ∏ (λ i → y ^ e i) ≡ y ^ Σ′ e
∏-pow {zero}  y e = refl
∏-pow {suc m} y e = trans (cong (y ^ e zero *_) (∏-pow y (e ∘ suc))) (sym (^-distribˡ-+-* y (e zero) (Σ′ (e ∘ suc))))

-- One letter: X ≤ y^L gives X^q ≤ y^{L·q}.
pow-comparison : ∀ {X y L} q → X ≤ y ^ L → X ^ q ≤ y ^ (L * q)
pow-comparison {X} {y} {L} q h =
  ≤-trans (^-monoˡ-≤ q h) (≤-reflexive (^-*-assoc y L q))

product-bound : ∀ {m} (X L q : Fin m → ℕ) (y n : ℕ) → 1 ≤ y →
  (∀ i → X i ≤ y ^ L i) → Σ′ (λ i → L i * q i) ≤ n → ∏ (λ i → X i ^ q i) ≤ y ^ n
product-bound X L q y n 1≤y h hs =
  ≤-trans (∏-mono (λ i → pow-comparison {X i} {y} {L i} (q i) (h i)))
    (≤-trans (≤-reflexive (∏-pow y (λ i → L i * q i))) (^-monoʳ-≤ y {{>-nonZero 1≤y}} hs))

-- With a constant overhead c_i per letter.
product-bound-const : ∀ {m} (X L q c : Fin m → ℕ) (y n : ℕ) → 1 ≤ y →
  (∀ i → X i ≤ y ^ L i) → Σ′ (λ i → L i * q i) ≤ n →
  ∏ (λ i → X i ^ q i * c i) ≤ ∏ c * y ^ n
product-bound-const X L q c y n 1≤y h hs =
  ≤-trans (≤-reflexive (∏-* (λ i → X i ^ q i) c))
    (≤-trans (*-monoˡ-≤ (∏ c) (product-bound X L q y n 1≤y h hs))
             (≤-reflexive (*-comm (y ^ n) (∏ c))))
