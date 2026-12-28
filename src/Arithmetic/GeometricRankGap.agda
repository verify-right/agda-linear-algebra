{-# OPTIONS --safe --without-K #-}
-- The gap between consecutive powers a^k and b^k, for a < b, is at least linear in k:
-- k·(b-a)·a^k ≤ a·b^k. Consequently, for any fixed D, h with h > 0, the power b^k
-- eventually dominates D·a^k by an explicit, computable threshold on k.
--
-- Eto, "The integers we thought we knew: Arithmetic tensor geometry through the proofs
-- of Alpöge and OpenAI", arXiv:2612.04265v1, https://arxiv.org/abs/2612.04265v1,
-- Proposition 5.5 (the growth-rate step bounding a power-budget ratio).
--
-- Source of the method. The bound comes from the first two terms of the binomial
-- expansion of b^k = (a + d)^k with d = b - a: the constant term a^k and the linear
-- term k·d·a^(k-1), which together are at most the full sum b^k because every binomial
-- summand is a natural number (hence nonnegative). This module proves that fact by a
-- direct induction (`core-gap`) rather than by instantiating the general binomial-sum
-- machinery of `Arithmetic.LargestGroup`, which targets preordered commutative
-- semirings with an explicit per-term bound U; here the two leading terms are compared
-- against each other directly, so no separate bound U is needed.
--
-- Direct constructive derivation from the standard binomial identity on ℕ; no new axioms.
module Arithmetic.GeometricRankGap where

open import Data.Nat.Base
  using (ℕ; zero; suc; _^_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero; >-nonZero⁻¹)
  renaming (_+_ to _+ₙ_; _*_ to _*ₙ_; _∸_ to _∸ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)

------------------------------------------------------------------------
-- Core step: the first two binomial terms of (a+d)^(suc m) — the constant term
-- a^(suc m) and the linear term (suc m)·d·a^m — sum to at most (a+d)^(suc m).

core-gap : ∀ a d m → a ^ suc m +ₙ suc m *ₙ d *ₙ a ^ m ≤ (a +ₙ d) ^ suc m
core-gap a d zero = NP.≤-reflexive (eq a d)
  where
  -- a^1 = a and (a+d)^1 = a+d, both by the right identity of ^ at exponent 1;
  -- the middle term suc zero · d · a^0 reduces to d by the identities of * and +.
  eq : ∀ a d → a ^ suc zero +ₙ suc zero *ₙ d *ₙ a ^ zero ≡ (a +ₙ d) ^ suc zero
  eq a d = PE.trans
    (PE.cong₂ _+ₙ_ (NP.*-identityʳ a)
      (PE.trans (PE.cong (suc zero *ₙ d *ₙ_) (PE.refl))
        (PE.trans (NP.*-identityʳ (suc zero *ₙ d)) (NP.*-identityˡ d))))
    (PE.sym (NP.*-identityʳ (a +ₙ d)))
core-gap a d (suc m) = NP.≤-trans step1 step2
  where
  X = a ^ m
  Y = (a +ₙ d) ^ suc m

  IH : a *ₙ X +ₙ suc m *ₙ d *ₙ X ≤ Y
  IH = core-gap a d m

  -- Expanding (a·X + e·d·X)·(a+d) splits off the two target terms plus a
  -- nonnegative remainder e·d·d·X, for any exponent count e (here e = suc m).
  -- Generalizing over e keeps every atom a plain quantified variable for
  -- solve-∀, avoiding mismatches between syntactically distinct occurrences
  -- of `suc m` and `suc (suc m)` under the solver's normal form.
  full-eq : ∀ a d X e →
    (a *ₙ X +ₙ e *ₙ d *ₙ X) *ₙ (a +ₙ d)
      ≡ a *ₙ (a *ₙ X) +ₙ suc e *ₙ d *ₙ (a *ₙ X) +ₙ e *ₙ d *ₙ d *ₙ X
  full-eq = solve-∀

  step1 : a *ₙ (a *ₙ X) +ₙ suc (suc m) *ₙ d *ₙ (a *ₙ X)
            ≤ (a *ₙ X +ₙ suc m *ₙ d *ₙ X) *ₙ (a +ₙ d)
  step1 = PE.subst (a *ₙ (a *ₙ X) +ₙ suc (suc m) *ₙ d *ₙ (a *ₙ X) ≤_)
            (PE.sym (full-eq a d X (suc m)))
            (NP.m≤m+n _ _)

  step2 : (a *ₙ X +ₙ suc m *ₙ d *ₙ X) *ₙ (a +ₙ d) ≤ (a +ₙ d) *ₙ Y
  step2 = PE.subst ((a *ₙ X +ₙ suc m *ₙ d *ₙ X) *ₙ (a +ₙ d) ≤_) (NP.*-comm Y (a +ₙ d))
            (NP.*-monoˡ-≤ (a +ₙ d) IH)

------------------------------------------------------------------------
-- Same statement with the exponent k ≥ 1 named directly, and the gap d written as
-- the truncated difference b ∸ a (exact, since a < b makes a ≤ b).

-- k·(b-a)·a^(k-1) ≤ b^k, for k = suc m.
power-gap : ∀ a b m {a<b : a < b} →
            a ^ suc m +ₙ suc m *ₙ (b ∸ₙ a) *ₙ a ^ m ≤ b ^ suc m
power-gap a b m {a<b} =
  PE.subst (λ x → a ^ suc m +ₙ suc m *ₙ (b ∸ₙ a) *ₙ a ^ m ≤ x ^ suc m)
    (NP.m+[n∸m]≡n (NP.<⇒≤ a<b))
    (core-gap a (b ∸ₙ a) m)

------------------------------------------------------------------------
-- Main result: k·(b-a)·a^k ≤ a·b^k, for a < b and every exponent k.
--
-- Eto, arXiv:2612.04265v1, Proposition 5.5.

geometric-rank-gap : ∀ a b k {a<b : a < b} → k *ₙ (b ∸ₙ a) *ₙ a ^ k ≤ a *ₙ b ^ k
geometric-rank-gap a b zero {a<b} = PE.subst (_≤ a *ₙ b ^ zero) (PE.sym (eq a b)) z≤n
  where
  eq : ∀ a b → zero *ₙ (b ∸ₙ a) *ₙ a ^ zero ≡ zero
  eq a b = PE.trans (PE.cong (_*ₙ a ^ zero) (NP.*-zeroˡ (b ∸ₙ a))) (NP.*-zeroˡ (a ^ zero))
geometric-rank-gap a b (suc m) {a<b} =
  PE.subst (_≤ a *ₙ b ^ suc m) eq step2
  where
  d = b ∸ₙ a

  -- Drop the nonnegative first term a^(suc m) from power-gap's sum: the second term
  -- alone, suc m·d·a^m, is already ≤ b^(suc m) (m≤n+m : n ≤ m + n).
  step1 : suc m *ₙ d *ₙ a ^ m ≤ b ^ suc m
  step1 = NP.≤-trans (NP.m≤n+m (suc m *ₙ d *ₙ a ^ m) (a ^ suc m)) (power-gap a b m {a<b})

  step2 : a *ₙ (suc m *ₙ d *ₙ a ^ m) ≤ a *ₙ b ^ suc m
  step2 = NP.*-monoʳ-≤ a step1

  -- a·(suc m·d·a^m) = suc m·d·(a·a^m) = suc m·d·a^(suc m), by the definitional
  -- unfolding a^(suc m) ≡ a·a^m and commutative-semiring rearrangement.
  eq-gen : ∀ a d X e → a *ₙ (e *ₙ d *ₙ X) ≡ e *ₙ d *ₙ (a *ₙ X)
  eq-gen = solve-∀

  eq : a *ₙ (suc m *ₙ d *ₙ a ^ m) ≡ suc m *ₙ d *ₙ a ^ suc m
  eq = eq-gen a d (a ^ m) (suc m)

------------------------------------------------------------------------
-- Computable threshold: for D, h with h > 0 and a < b, D·a^k ≤ h·b^k holds once the
-- exponent k reaches the explicit bound D·a.
--
-- The threshold needs a > 0 ("positive naturals"): a = 0 would make the hypothesis
-- D·a ≤ k hold already at k = 0 for every D, while D·a^0 = D ≤ h·1 = h can fail.

power-dominance-threshold :
  ∀ D h a b k {0<a : 0 < a} {a<b : a < b} {0<h : NonZero h} →
  D *ₙ a ≤ k → D *ₙ a ^ k ≤ h *ₙ b ^ k
power-dominance-threshold D h a b zero {0<a} {a<b} {0<h} Da≤0 =
  PE.subst (_≤ h *ₙ b ^ zero) (PE.sym (eq D a D≡0)) z≤n
  where
  D≡0 : D ≡ zero
  D≡0 = NP.m*n≡0⇒m≡0 D a {{>-nonZero 0<a}} (NP.n≤0⇒n≡0 Da≤0)
  eq : ∀ D a → D ≡ zero → D *ₙ a ^ zero ≡ zero
  eq D a refl = solve-∀
power-dominance-threshold D h a b (suc m) {0<a} {a<b} {0<h} Da≤k =
  NP.≤-trans Da^k≤first
    (NP.≤-trans (NP.*-monoʳ-≤ h (NP.m≤n+m _ _)) h·power-gap)
  where
  d = b ∸ₙ a
  0<d : 0 < d
  0<d = NP.m<n⇒0<n∸m a<b
  instance
    nz-h : NonZero h
    nz-h = 0<h
    nz-d : NonZero d
    nz-d = >-nonZero 0<d
    nz-hd : NonZero (h *ₙ d)
    nz-hd = NP.m*n≢0 h d

  -- D·a ≤ suc m ≤ suc m·(h·d) = h·(suc m·d)
  D·a≤h·sucm·d : D *ₙ a ≤ h *ₙ (suc m *ₙ d)
  D·a≤h·sucm·d = NP.≤-trans Da≤k
    (NP.≤-trans (NP.m≤m*n (suc m) (h *ₙ d)) (NP.≤-reflexive (eq2 h (suc m) d)))
    where
    eq2 : ∀ h m d → m *ₙ (h *ₙ d) ≡ h *ₙ (m *ₙ d)
    eq2 = solve-∀

  -- D·a^(suc m) = (D·a)·a^m ≤ h·(suc m·d)·a^m = h·(suc m·d·a^m)
  Da^k≤first : D *ₙ a ^ suc m ≤ h *ₙ (suc m *ₙ d *ₙ a ^ m)
  Da^k≤first = PE.subst₂ _≤_ (eq3 D a (a ^ m)) (eq4 h (suc m *ₙ d) (a ^ m))
    (NP.*-monoˡ-≤ (a ^ m) D·a≤h·sucm·d)
    where
    eq3 : ∀ D a X → D *ₙ a *ₙ X ≡ D *ₙ (a *ₙ X)
    eq3 = solve-∀
    eq4 : ∀ h e X → h *ₙ e *ₙ X ≡ h *ₙ (e *ₙ X)
    eq4 = solve-∀

  h·power-gap : h *ₙ (a ^ suc m +ₙ suc m *ₙ d *ₙ a ^ m) ≤ h *ₙ b ^ suc m
  h·power-gap = NP.*-monoʳ-≤ h (power-gap a b m {a<b})
