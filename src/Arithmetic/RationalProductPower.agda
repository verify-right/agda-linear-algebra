{-# OPTIONS --safe --without-K #-}
module Arithmetic.RationalProductPower where

open import Arithmetic.FinProductPower
open import Arithmetic.OverheadElim using (overhead-elim-bounded)
open import Data.Nat.Base using (ℕ; _≤_; _^_; _*_; _+_; _∸_; suc)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open ≤-Reasoning

-- The cleared inequality makes sense even when b is zero.
product : ∀ {m} (X L : Fin m → ℕ) a b →
  (∀ i → b ^ L i * X i ≤ a ^ L i) → b ^ Σ′ L * ∏ X ≤ a ^ Σ′ L
product X L a b h = begin
  b ^ Σ′ L * ∏ X             ≡⟨ cong (_* ∏ X) (sym (∏-pow b L)) ⟩
  ∏ (λ i → b ^ L i) * ∏ X   ≡˘⟨ ∏-* (λ i → b ^ L i) X ⟩
  ∏ (λ i → b ^ L i * X i)   ≤⟨ ∏-mono h ⟩
  ∏ (λ i → a ^ L i)         ≡⟨ ∏-pow a L ⟩
  a ^ Σ′ L ∎

-- Fill the unused length with factors of value one.
pad : ∀ a b s n x → b ≤ a → s ≤ n → b ^ s * x ≤ a ^ s → b ^ n * x ≤ a ^ n
pad a b s n x ba sn h = begin
  b ^ n * x             ≡˘⟨ cong (_* x) (split b) ⟩
  b ^ k * b ^ s * x     ≡⟨ *-assoc (b ^ k) (b ^ s) x ⟩
  b ^ k * (b ^ s * x)   ≤⟨ *-mono-≤ (^-monoˡ-≤ k ba) h ⟩
  a ^ k * a ^ s         ≡⟨ split a ⟩
  a ^ n ∎
  where
  k = n ∸ s
  split : ∀ y → y ^ k * y ^ s ≡ y ^ n
  split y = trans (sym (^-distribˡ-+-* y k s)) (cong (y ^_) (m∸n+n≡m sn))

blocks : ∀ {m} (X L q c : Fin m → ℕ) a b n → b ≤ a →
  (∀ i → b ^ L i * X i ≤ a ^ L i) → Σ′ (λ i → L i * q i) ≤ n →
  b ^ n * ∏ (λ i → X i ^ q i * c i) ≤ ∏ c * a ^ n
blocks X L q c a b n ba h hn = begin
  b ^ n * ∏ (λ i → Y i * c i) ≡⟨ cong (b ^ n *_) (∏-* Y c) ⟩
  b ^ n * (∏ Y * ∏ c)         ≡˘⟨ *-assoc (b ^ n) (∏ Y) (∏ c) ⟩
  b ^ n * ∏ Y * ∏ c           ≤⟨ *-monoˡ-≤ (∏ c) (pad a b (Σ′ E) n (∏ Y) ba hn (product Y E a b step)) ⟩
  a ^ n * ∏ c                 ≡⟨ *-comm (a ^ n) (∏ c) ⟩
  ∏ c * a ^ n ∎
  where
  Y = λ i → X i ^ q i
  E = λ i → L i * q i
  step : ∀ i → b ^ E i * Y i ≤ a ^ E i
  step i = ≤-trans (≤-reflexive (trans (cong (_* Y i) (sym (^-*-assoc b (L i) (q i))))
    (sym (^-distribʳ-* (q i) (b ^ L i) (X i)))))
    (pow-comparison {b ^ L i * X i} {a} {L i} (q i) (h i))

compare-rates : ∀ D N (P : ℕ → ℕ) a b r s →
  (∀ n → N ≤ n → P n ≤ suc n ^ D) →
  (∀ n → N ≤ n → b ^ n * r ^ n ≤ P n * (a ^ n * s ^ n)) → b * r ≤ a * s
compare-rates D N P a b r s bd h = overhead-elim-bounded D N P (b * r) (a * s) bd λ n hn →
  ≤-trans (≤-reflexive (^-distribʳ-* n b r))
    (≤-trans (h n hn) (≤-reflexive (cong (P n *_) (sym (^-distribʳ-* n a s)))))
