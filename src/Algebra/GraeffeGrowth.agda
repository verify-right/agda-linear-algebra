{-# OPTIONS --safe --without-K #-}
-- The reciprocal of the Graeffe polynomial and its Newton recurrence.
--
-- Let P(T) = 1 + c₁T + … over a commutative ring, Q = graeffe P, so Q(T²) = P(T)·P(−T)
-- (`Polynomial.Graeffe.graeffe-identity`). Write H = 1/Q = Σ hₖTᵏ and bⱼ = powerSum Q j = powerSum P (2j).
--   `inverse`, `inverse-⊛`: the coefficients of 1/p, computed by hₙ = −Σ_{1≤i≤n} pᵢhₙ₋ᵢ, satisfy p ⊛ h = δ;
--   `recurrence`: k·hₖ = Σ_{0≤j≤k} bⱼhₖ₋ⱼ;
--   `recurrence-shift`: the same with b₀ = 0 removed, (m+1)·h_{m+1} = Σ_{j≤m} b_{j+1}h_{m−j}.
-- Proof of `recurrence`. Modulo Tᴺ, H·Q = 1, so a = Q·T H′ is the logarithmic derivative of H.
-- `Polynomial.LogDerivative.logD-rational` (with P := 1) identifies its coefficients with the power sums
-- of Q, and `logD-recurrence` gives k·hₖ = [Tᵏ] H·a. No coefficient is divided.
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., 2012, §4.7.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.GraeffeGrowth {c ℓ} (R : CommutativeRing c ℓ) where

import Data.Nat.Properties as NP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
open import Data.List.Base using (List; []; _∷_)
open import Polynomial.ListRing R using (Poly; coeff; const; _*ₚ_; hd; tl; at; polyRing)
open import Polynomial.ListTruncated R using (_≈[_]_; agree; truncated)
open import Polynomial.PowerSumRecursion R
  using (Series; delay; _⊛_; ⊛-hd; ⊛-local; ⊛-coeff; θ; coeff-θ; ×-zero; powerSum; powerSum-unique)
open import Polynomial.Graeffe R using (graeffe; hd-graeffe; powerSum-graeffe)
open import Polynomial.LogDerivative R using (series; coeff-series; module Truncation)
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Ring ring using (-0#≈0#)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-congʳ)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

-- The unit sequence 1, 0, 0, …
δ : Series
δ zero = 1#
δ (suc n) = 0#

private
  dot : Poly → Poly → Carrier
  dot [] h = 0#
  dot (x ∷ c) [] = 0#
  dot (x ∷ c) (y ∷ h) = x * y + dot c h

  dot-nil : ∀ q → dot q [] ≈ 0#
  dot-nil [] = refl
  dot-nil (x ∷ q) = refl

  -- history p n = hₙ ∷ hₙ₋₁ ∷ … ∷ h₀.
  history : Poly → ℕ → Poly
  history p zero = 1# ∷ []
  history p (suc n) = (- dot (tl p) (history p n)) ∷ history p n

-- The coefficients of 1/p, for p with constant coefficient 1.
inverse : Poly → Series
inverse p n = hd (history p n)

private
  dot-⊛ : ∀ p q n → dot q (history p n) ≈ (q ⊛ inverse p) n
  dot-⊛ p [] n = refl
  dot-⊛ p (x ∷ q) zero = +-congˡ (sym (trans (sym (dot-nil q)) refl))
  dot-⊛ p (x ∷ q) (suc n) = +-congˡ (dot-⊛ p q n)

inverse-⊛ : ∀ p → hd p ≈ 1# → ∀ n → (p ⊛ inverse p) n ≈ δ n
inverse-⊛ p h zero = trans (⊛-hd p (inverse p) 0) (trans (+-identityʳ _) (trans (*-congʳ h) (*-identityˡ 1#)))
inverse-⊛ p h (suc n) = trans (⊛-hd p (inverse p) (suc n))
  (trans (+-cong (trans (*-congʳ h) (*-identityˡ _)) (sym (dot-⊛ p (tl p) n))) (-‿inverseˡ _))

private
  coeff-one : ∀ n → coeff (const 1#) n ≈ δ n
  coeff-one zero = refl
  coeff-one (suc n) = refl

  powerSum-one : ∀ n → powerSum (const 1#) n ≈ 0#
  powerSum-one n = sym (powerSum-unique (const 1#) refl e n)
    where
    e : ∀ n → (const 1# ⊛ (λ _ → 0#)) n ≈ - coeff (θ (const 1#)) n
    e zero = trans (+-identityʳ _) (trans (zeroʳ 1#) (sym -0#≈0#))
    e (suc n) = trans (+-identityʳ _) (trans (zeroʳ 1#)
      (sym (trans (-‿cong (trans (coeff-θ (const 1#) (suc n)) (×-zero (suc n)))) -0#≈0#)))

module _ (P : Poly) (hP : hd P ≈ 1#) where

  hQ : hd (graeffe P) ≈ 1#
  hQ = hd-graeffe P hP

  -- hₖ, the coefficients of 1/Q.
  h : Series
  h = inverse (graeffe P)

  -- bⱼ = powerSum Q j.
  b : Series
  b = powerSum (graeffe P)

  b-even : ∀ j → b j ≈ powerSum P (2 ℕ.* j)
  b-even = powerSum-graeffe P hP

  h-inverse : ∀ n → (graeffe P ⊛ h) n ≈ δ n
  h-inverse = inverse-⊛ (graeffe P) hQ

  -- k·hₖ = Σ_{j ≤ k} bⱼ hₖ₋ⱼ.
  recurrence : ∀ N k → k < N → k × h k ≈ (series N b ⊛ h) k
  recurrence N k k<N = begin
    k × h k                      ≈⟨ ×-congʳ k (sym (coeff-series N h k k<N)) ⟩
    k × coeff Hs k               ≈⟨ logD-recurrence logD-H k k<N ⟩
    coeff (Hs *ₚ a) k            ≈⟨ sym (⊛-coeff Hs a k) ⟩
    (Hs ⊛ coeff a) k             ≈⟨ ⊛-local Hs k (λ m m≤k → trans (a-coeff m (below m≤k)) (sym (coeff-series N b m (below m≤k)))) ⟩
    (Hs ⊛ coeff B) k             ≈⟨ ⊛-coeff Hs B k ⟩
    coeff (Hs *ₚ B) k            ≈⟨ at (CommutativeRing.*-comm polyRing Hs B) k ⟩
    coeff (B *ₚ Hs) k            ≈⟨ sym (⊛-coeff B Hs k) ⟩
    (B ⊛ coeff Hs) k             ≈⟨ ⊛-local B k (λ m m≤k → coeff-series N h m (below m≤k)) ⟩
    (B ⊛ h) k                    ∎
    where
    open SetoidReasoning setoid
    open Truncation N
    module T = CommutativeRing (truncated N)
    Q = graeffe P
    Hs = series N h
    B = series N b
    a = Q *ₚ θ Hs
    below : ∀ {m} → m ℕ.≤ k → m < N
    below m≤k = NP.≤-<-trans m≤k k<N

    inv : Hs *ₚ Q ≈[ N ] const 1#
    inv = agree λ m m<N → trans (at (CommutativeRing.*-comm polyRing Hs Q) m)
      (trans (sym (⊛-coeff Q Hs m))
        (trans (⊛-local Q m (λ i i≤m → coeff-series N h i (NP.≤-<-trans i≤m m<N)))
          (trans (h-inverse m) (sym (coeff-one m)))))

    logD-H : LogD Hs a
    logD-H = T.sym (T.trans (T.sym (T.*-assoc Hs Q (θ Hs))) (T.trans (T.*-congʳ inv) (T.*-identityˡ (θ Hs))))

    a-coeff : ∀ m → m < N → coeff a m ≈ b m
    a-coeff m m<N = trans (sym (trans (+-congʳ (powerSum-one m)) (+-identityˡ _)))
      (logD-rational {Hs} {const 1#} {Q} {a} refl hQ inv logD-H m m<N)

  recurrence-shift : ∀ m → suc m × h (suc m) ≈ (series (suc m) (λ j → b (suc j)) ⊛ h) m
  recurrence-shift m = trans (recurrence (suc (suc m)) (suc m) (NP.n<1+n (suc m)))
    (trans (+-congʳ (zeroˡ (h (suc m)))) (+-identityˡ _))
