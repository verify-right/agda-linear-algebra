{-# OPTIONS --safe --without-K #-}
-- An explicit threshold absorbing the prime-count multiplier of the CRT price bound
-- (Arithmetic.CRTPriceBound.step-price) into a small increase of an exponential rate.
--
-- Eto, The Integers We Thought We Knew, v1, Lemma 6.3 (p. 29), Appendix B.4 (p. 55).
-- https://arxiv.org/abs/2612.04265v1
--
-- Setting. step-price bounds R(Z) ≤ P · B for a prime count P and a per-modulus bound B.
-- When B itself grows like an exponential 2^(m·c) in the tensor power m (as in Eto's lemma,
-- where B = exp(m s / w(y))), the factor P is a fixed multiplier independent of m, so for m
-- large enough it is dominated by raising the exponential's rate c by any fixed positive gap
-- g: P ≤ 2^(m·g) once m is at least the threshold P, giving
--     P · 2^(m·c) ≤ 2^(m·(g + c)).
-- This is `absorb` below. The threshold is explicit and needs no asymptotic notation: m ≥ P
-- already suffices, because n ≤ 2^n for every natural n (`n≤2^n`).
--
-- Rational gap. A rational gap g = a/b (a > 0, b : ℕ) has no direct meaning for a natural
-- exponent m·g, so the statement is cleared of denominators: the threshold for g = a/b
-- compares P^b against 2^(m·a), which is the inequality P ≤ 2^(m·a/b) raised to the b-th power.
-- `prime-count-threshold-rational` and `absorb-rational` give the explicit threshold m ≥ P^b.
--
-- Direct constructive strengthening of the natural-number form of the CRTPriceBound multiplier;
-- no new axioms.
module Arithmetic.CRTLoss where

open import Data.Nat.Base using (ℕ; zero; suc; _^_; _≤_; NonZero; z≤n)
  renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

------------------------------------------------------------------------
-- Every natural number is dominated by 2 raised to itself.

n≤2^n : ∀ n → n ≤ 2 ^ n
n≤2^n zero    = z≤n
n≤2^n (suc n) = PE.subst (suc n ≤_) (PE.sym double) step
  where
  x*2≡x+x : ∀ x → x *ₙ 2 ≡ x +ₙ x
  x*2≡x+x = solve-∀

  double : 2 ^ suc n ≡ 2 ^ n +ₙ 2 ^ n
  double = PE.trans (NP.*-comm 2 (2 ^ n)) (x*2≡x+x (2 ^ n))

  step : suc n ≤ 2 ^ n +ₙ 2 ^ n
  step = NP.+-mono-≤ (NP.m^n>0 2 n) (n≤2^n n)

------------------------------------------------------------------------
-- The threshold for a natural gap: m₀ = P.

-- For prime count P and positive gap g, P ≤ 2^(m·g) once m ≥ P.
prime-count-threshold : ∀ P g .{{_ : NonZero g}} → ∀ m → P ≤ m → P ≤ 2 ^ (m *ₙ g)
prime-count-threshold P g m P≤m =
  NP.≤-trans (n≤2^n P)
    (NP.≤-trans (NP.^-monoʳ-≤ 2 {{_}} P≤m)
      (NP.^-monoʳ-≤ 2 {{_}} (NP.m≤m*n m g)))

-- Absorption: a per-modulus rate c can absorb a fixed prime count P by raising the rate by g.
absorb : ∀ P c g .{{_ : NonZero g}} m → P ≤ m →
         P *ₙ 2 ^ (m *ₙ c) ≤ 2 ^ (m *ₙ (g +ₙ c))
absorb P c g m P≤m =
  PE.subst (P *ₙ 2 ^ (m *ₙ c) ≤_) (PE.sym split)
    (NP.*-mono-≤ (prime-count-threshold P g m P≤m) NP.≤-refl)
  where
  split : 2 ^ (m *ₙ (g +ₙ c)) ≡ 2 ^ (m *ₙ g) *ₙ 2 ^ (m *ₙ c)
  split = PE.trans (PE.cong (2 ^_) (NP.*-distribˡ-+ m g c)) (NP.^-distribˡ-+-* 2 (m *ₙ g) (m *ₙ c))

------------------------------------------------------------------------
-- Rational gap g = a / b, cleared of denominators: compare P^b against 2^(m·a).

-- For prime count P and positive rational gap a / b, P^b ≤ 2^(m·a) once m ≥ P^b.
-- (n≤2^n applied to the single number P^b, then m·a ≥ P^b once m ≥ P^b and a ≥ 1.)
prime-count-threshold-rational : ∀ P a .{{_ : NonZero a}} b → ∀ m → P ^ b ≤ m → P ^ b ≤ 2 ^ (m *ₙ a)
prime-count-threshold-rational P a b m Pᵇ≤m =
  NP.≤-trans (n≤2^n (P ^ b))
    (NP.^-monoʳ-≤ 2 {{_}} (NP.≤-trans Pᵇ≤m (NP.m≤m*n m a)))

-- Absorption for a rational gap: P^b (not P) is absorbed into a rate raised by a / b.
absorb-rational : ∀ P c a .{{_ : NonZero a}} b m → P ^ b ≤ m →
                  (P *ₙ 2 ^ (m *ₙ c)) ^ b ≤ 2 ^ (m *ₙ (a +ₙ b *ₙ c))
absorb-rational P c a b m Pᵇ≤m =
  PE.subst (_≤ 2 ^ (m *ₙ (a +ₙ b *ₙ c))) (PE.sym pow-distrib)
    (NP.≤-trans (NP.*-mono-≤ (prime-count-threshold-rational P a b m Pᵇ≤m) NP.≤-refl) (NP.≤-reflexive split))
  where
  pow-distrib : (P *ₙ 2 ^ (m *ₙ c)) ^ b ≡ P ^ b *ₙ (2 ^ (m *ₙ c)) ^ b
  pow-distrib = NP.^-distribʳ-* b P (2 ^ (m *ₙ c))

  pow-pow : (2 ^ (m *ₙ c)) ^ b ≡ 2 ^ (m *ₙ c *ₙ b)
  pow-pow = NP.^-*-assoc 2 (m *ₙ c) b

  exponent-eq : m *ₙ a +ₙ m *ₙ c *ₙ b ≡ m *ₙ (a +ₙ b *ₙ c)
  exponent-eq = exponent-eq-∀ m a c b
    where
    exponent-eq-∀ : ∀ m a c b → m *ₙ a +ₙ m *ₙ c *ₙ b ≡ m *ₙ (a +ₙ b *ₙ c)
    exponent-eq-∀ = solve-∀

  split : 2 ^ (m *ₙ a) *ₙ (2 ^ (m *ₙ c)) ^ b ≡ 2 ^ (m *ₙ (a +ₙ b *ₙ c))
  split = PE.trans (PE.cong (2 ^ (m *ₙ a) *ₙ_) pow-pow)
            (PE.trans (PE.sym (NP.^-distribˡ-+-* 2 (m *ₙ a) (m *ₙ c *ₙ b))) (PE.cong (2 ^_) exponent-eq))
