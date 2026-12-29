{-# OPTIONS --safe --without-K #-}
-- A 2-adic square root of d ≡ 1 (mod 8), as a `Root` (Arithmetic.QuadraticSplitPrime).
--
-- Hensel's lemma at p = 2 needs one more bit than at odd p. Write ρₖ = 2mₖ + 1 and keep the invariant
--   d = ρₖ² − 2^{k+3}·sₖ.
-- With P = 2ᵏ, put m′ = m + 2P·s and s′ = s(m+1) + P·s². Then ρ′ = ρ + 4P·s and ρ′² − d = 2^{k+4}·s′, so the
-- invariant holds at k + 1, and ρₖ₊₁ − ρₖ = 4P·s is divisible by 2ᵏ. Hence pᵏ ∣ ρₖ² − d and pᵏ ∣ ρₖ₊₁ − ρₖ, as `Root` requires.
-- Reference: Neukirch, Algebraic Number Theory, Ch. II, Prop. 5.7 (squares in ℤ₂×).
module Arithmetic.QuadraticTwoAdic where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; _-_ to _-ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticSplitPrime using (Root; pw)
open import Arithmetic.QuadraticSplitSystem using (split-system)
open import Arithmetic.HeightLeIdeal using (ValSystem)
open import Data.Nat.Primality using (Prime)

-- P k = 2ᵏ.
P2 : ℕ → ℤ
P2 zero = + 1
P2 (suc k) = (+ 2) *ᶻ P2 k

pw≡P2 : ∀ {q} → base q ≡ 2 → ∀ k → pw q k ≡ P2 k
pw≡P2 {q} b k = P.trans (P.cong (λ z → + (z ℕ.^ k)) b) (go k)
  where
  go : ∀ k → + (2 ℕ.^ k) ≡ P2 k
  go zero = refl
  go (suc k) = P.trans (ZP.pos-* 2 (2 ℕ.^ k)) (P.cong (λ z → (+ 2) *ᶻ z) (go k))

module _ (d : ℤ) (t : ℤ) (hd : d ≡ (+ 1) +ᶻ (+ 8) *ᶻ t) where

  St : ℕ → Set
  St k = Σ ℤ (λ m → Σ ℤ (λ s → d ≡ ((+ 2) *ᶻ m +ᶻ + 1) *ᶻ ((+ 2) *ᶻ m +ᶻ + 1) -ᶻ ((+ 8) *ᶻ P2 k) *ᶻ s))

  step : ∀ k → St k → St (suc k)
  step k (m , s , e) = (m +ᶻ (+ 2) *ᶻ P2 k *ᶻ s) , (s *ᶻ (m +ᶻ + 1) +ᶻ P2 k *ᶻ (s *ᶻ s)) ,
    P.trans e (go (P2 k) m s)
    where go : ∀ P m s → ((+ 2) *ᶻ m +ᶻ + 1) *ᶻ ((+ 2) *ᶻ m +ᶻ + 1) -ᶻ ((+ 8) *ᶻ P) *ᶻ s
                 ≡ ((+ 2) *ᶻ (m +ᶻ (+ 2) *ᶻ P *ᶻ s) +ᶻ + 1) *ᶻ ((+ 2) *ᶻ (m +ᶻ (+ 2) *ᶻ P *ᶻ s) +ᶻ + 1)
                   -ᶻ ((+ 8) *ᶻ ((+ 2) *ᶻ P)) *ᶻ (s *ᶻ (m +ᶻ + 1) +ᶻ P *ᶻ (s *ᶻ s))
          go = solve-∀

  base-st : St 0
  base-st = + 0 , ℤ.- t , P.trans hd (solve-wrap t)
    where solve-wrap : ∀ t → (+ 1) +ᶻ (+ 8) *ᶻ t ≡ ((+ 2) *ᶻ + 0 +ᶻ + 1) *ᶻ ((+ 2) *ᶻ + 0 +ᶻ + 1) -ᶻ ((+ 8) *ᶻ + 1) *ᶻ (ℤ.- t)
          solve-wrap = solve-∀

  st : ∀ k → St k
  st zero = base-st
  st (suc k) = step k (st k)

  ρ2 : ℕ → ℤ
  ρ2 k = (+ 2) *ᶻ proj₁ (st k) +ᶻ + 1

  private
    m₀ s₀ : ∀ k → ℤ
    m₀ k = proj₁ (st k)
    s₀ k = proj₁ (proj₂ (st k))
    e₀ : ∀ k → d ≡ ρ2 k *ᶻ ρ2 k -ᶻ ((+ 8) *ᶻ P2 k) *ᶻ s₀ k
    e₀ k = proj₂ (proj₂ (st k))

    sq-lem : ∀ r P s → r *ᶻ r -ᶻ (r *ᶻ r -ᶻ ((+ 8) *ᶻ P) *ᶻ s) ≡ ((+ 8) *ᶻ s) *ᶻ P
    sq-lem = solve-∀

    co-lem : ∀ m P s → ((+ 2) *ᶻ (m +ᶻ (+ 2) *ᶻ P *ᶻ s) +ᶻ + 1) -ᶻ ((+ 2) *ᶻ m +ᶻ + 1) ≡ ((+ 4) *ᶻ s) *ᶻ P
    co-lem = solve-∀

  ρ2-square : ∀ k → P2 k ∣ ρ2 k *ᶻ ρ2 k -ᶻ d
  ρ2-square k = divides ((+ 8) *ᶻ s₀ k) (P.trans (P.cong (λ z → ρ2 k *ᶻ ρ2 k -ᶻ z) (e₀ k)) (sq-lem (ρ2 k) (P2 k) (s₀ k)))

  ρ2-cohere : ∀ k → P2 k ∣ ρ2 (suc k) -ᶻ ρ2 k
  ρ2-cohere k = divides ((+ 4) *ᶻ s₀ k) (co-lem (m₀ k) (P2 k) (s₀ k))

  -- A square root of d in ℤ₂ for d ≡ 1 (mod 8), as a `Root` at any q with base q = 2.
  two-adic-root : ∀ {q} → base q ≡ 2 → Root d q
  two-adic-root {q} b = record
    { ρ = ρ2
    ; square = λ k → P.subst (λ z → z ∣ ρ2 k *ᶻ ρ2 k -ᶻ d) (P.sym (pw≡P2 b k)) (ρ2-square k)
    ; cohere = λ k → P.subst (λ z → z ∣ ρ2 (suc k) -ᶻ ρ2 k) (P.sym (pw≡P2 b k)) (ρ2-cohere k) }

  -- The two primes above 2 for d ≡ 1 (mod 8).
  split-system-2 : ∀ {q} (pp : Prime (base q)) → base q ≡ 2 → ValSystem d q
  split-system-2 pp b = split-system pp (two-adic-root b)
