{-# OPTIONS --safe --without-K #-}
-- Elimination of a polynomial overhead from a power inequality.
--
-- The proof of Theorem 2.2 in Christandl et al. (https://arxiv.org/abs/2411.15789v2)
-- absorbs a polynomial term count. Here x ≤ (n+1)^(D/n) · y is assumed for
-- all large n, where (n+1)^D counts the terms of a decomposition and D is fixed.  The
-- factor (n+1)^(D/n) tends to 1, so the bound should give x ≤ y.  In natural numbers
-- the roots are cleared:
--
--   hypothesis   x ^ n ≤ (n+1) ^ D * y ^ n   for all n ≥ N,
--   conclusion   x ≤ y.
--
-- Argument.  Suppose y < x.  If y = 0 then x ^ n > 0 = y ^ n contradicts the
-- hypothesis at n = N+1.  If y ≥ 1 take n = y·(t+1).  Since (1 + 1/y)^y ≥ 2
-- (the first two binomial terms, `Arithmetic.GeometricRankGap.core-gap`),
--   x ^ n ≥ (y+1) ^ n ≥ 2 ^ (t+1) · y ^ n,
-- while `Arithmetic.PolyAbsorb.poly-absorb` gives (n+1)^D ≤ (t²+1)^D ≤ 2^t as soon as
-- 16·D² ≤ t and y+1 ≤ t.  Hence (n+1)^D · y^n < x^n, a contradiction.
--
-- Explicit threshold.  `witness-power` is the failing power; it depends only on
-- (D, N, y).  `overhead-gap` returns it together with the strict violation, so a client
-- with a modulus (for instance a rate-transfer statement with explicit ε) can read off
-- the power at which its hypothesis must fail.
--
-- Relation to existing modules.  This module uses `PolyAbsorb.poly-absorb` (overhead
-- against 2^t) and `GeometricRankGap.core-gap` (the factor 2 per y steps).  It does not
-- replace them.  `CRTLoss.absorb` bounds a prime-count overhead by 2^(m·g), which is the
-- same absorption in the exponent; stating its clients through `overhead-elim-bounded`
-- (P n = the count, D fixed) is possible. Given a polynomial bound and the
-- cleared inequality, `overhead-gap` gives an explicit n refuting y < x.
--
-- This is a constructive (ℕ, no reals or limits) form of the standard fact that
-- polynomial factors do not change exponential growth rates.  No axioms.
module Arithmetic.OverheadElim where

open import Arithmetic.PolyAbsorb using (poly-absorb)
open import Arithmetic.GeometricRankGap using (core-gap)
open import Data.Nat.Base
  using (ℕ; zero; suc; z≤n; s≤s; _≤_; _<_; _^_; >-nonZero) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- Explicit thresholds.
threshold : ℕ → ℕ → ℕ → ℕ
threshold D N y = 16 *ₙ (D *ₙ D) +ₙ suc y +ₙ N

witness-power : ℕ → ℕ → ℕ → ℕ
witness-power D N zero    = suc N
witness-power D N (suc m) = suc m *ₙ suc (threshold D N (suc m))

private
  pos : ∀ x n → 0 < x → 0 < x ^ n
  pos x n p = m^n>0 x {{>-nonZero p}} n

  e2 : ∀ a p → 2 *ₙ (a *ₙ p) ≡ a *ₙ p +ₙ a *ₙ 1 *ₙ p
  e2 = solve-∀

  -- (y+1)^y ≥ 2·y^y for y ≥ 1.
  double : ∀ m → 2 *ₙ suc m ^ suc m ≤ suc (suc m) ^ suc m
  double m = ≤-trans (≤-reflexive (e2 (suc m) (suc m ^ m))) (≤-trans (core-gap (suc m) 1 m) (≤-reflexive (cong (_^ suc m) (+-comm (suc m) 1))))

  -- (y+1)^(y·s) ≥ 2^s · y^(y·s).
  grow : ∀ m s → 2 ^ s *ₙ suc m ^ (suc m *ₙ s) ≤ suc (suc m) ^ (suc m *ₙ s)
  grow m s = ≤-trans (≤-reflexive (sym lhs)) (≤-trans (^-monoˡ-≤ s (double m)) (≤-reflexive (^-*-assoc (suc (suc m)) (suc m) s)))
    where
    lhs : (2 *ₙ suc m ^ suc m) ^ s ≡ 2 ^ s *ₙ suc m ^ (suc m *ₙ s)
    lhs = trans (^-distribʳ-* s 2 (suc m ^ suc m)) (cong (2 ^ s *ₙ_) (^-*-assoc (suc m) (suc m) s))

  -- y·(t+1) ≤ t·t when y+1 ≤ t.
  lin : ∀ y t → suc y ≤ t → y *ₙ suc t ≤ t *ₙ t
  lin y t le = ≤-trans (≤-trans (≤-reflexive (*-suc y t)) (+-monoˡ-≤ (y *ₙ t) (≤-trans (n≤1+n y) le)))
                 (*-monoˡ-≤ t le)

  gap-pos : ∀ D N x m → suc m < x →
    let y = suc m ; t = threshold D N y ; n = y *ₙ suc t
    in (suc n ^ D) *ₙ (y ^ n) < x ^ n
  gap-pos D N x m lt = <-≤-trans (≤-<-trans (*-monoˡ-≤ (y ^ n) A) mid) (≤-trans B (^-monoˡ-≤ n lt))
    where
    y = suc m
    t = threshold D N y
    n = y *ₙ suc t
    sy≤t : suc y ≤ t
    sy≤t = ≤-trans (m≤n+m (suc y) (16 *ₙ (D *ₙ D))) (m≤m+n _ N)
    16≤t : 16 *ₙ (D *ₙ D) ≤ t
    16≤t = ≤-trans (m≤m+n _ (suc y)) (m≤m+n _ N)
    A : suc n ^ D ≤ 2 ^ t
    A = ≤-trans (^-monoˡ-≤ D (≤-trans (s≤s (lin y t sy≤t)) (≤-reflexive (+-comm 1 (t *ₙ t))))) (poly-absorb D t 16≤t)
    mid : 2 ^ t *ₙ y ^ n < 2 ^ suc t *ₙ y ^ n
    mid = *-monoˡ-< (y ^ n) {{>-nonZero (pos y n (s≤s z≤n))}} (^-monoʳ-< 2 (s≤s (s≤s z≤n)) (n<1+n t))
    B : 2 ^ suc t *ₙ y ^ n ≤ suc y ^ n
    B = grow m (suc t)

-- A power at which the overhead bound fails whenever y < x.
overhead-gap : ∀ D N x y → y < x →
  Σ ℕ λ n → N ≤ n × (suc n ^ D) *ₙ (y ^ n) < x ^ n
overhead-gap D N x zero lt = suc N , n≤1+n N ,
  ≤-<-trans (≤-reflexive (*-zeroʳ (suc (suc N) ^ D))) (pos x (suc N) lt)
overhead-gap D N x (suc m) lt = witness-power D N (suc m) , N≤n , gap-pos D N x m lt
  where
  t = threshold D N (suc m)
  N≤n : N ≤ witness-power D N (suc m)
  N≤n = ≤-trans (m≤n+m N _) (≤-trans (n≤1+n t) (m≤m+n (suc t) (m *ₙ suc t)))

-- Cleared overhead elimination.
overhead-elim : ∀ D N x y → (∀ n → N ≤ n → x ^ n ≤ (suc n ^ D) *ₙ (y ^ n)) → x ≤ y
overhead-elim D N x y h with y <? x
... | no ¬lt = ≮⇒≥ ¬lt
... | yes lt with overhead-gap D N x y lt
...   | n , Nn , strict = ⊥-elim (<⇒≱ strict (h n Nn))

-- Version with an arbitrary overhead function P bounded by (n+1)^D; this is the
-- interface for moduli of the form "P(n)·y^n" where P counts decomposition terms.
overhead-elim-bounded : ∀ D N (P : ℕ → ℕ) x y → (∀ n → N ≤ n → P n ≤ suc n ^ D) →
  (∀ n → N ≤ n → x ^ n ≤ P n *ₙ (y ^ n)) → x ≤ y
overhead-elim-bounded D N P x y bd h =
  overhead-elim D N x y (λ n Nn → ≤-trans (h n Nn) (*-monoˡ-≤ (y ^ n) (bd n Nn)))
