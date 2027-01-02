{-# OPTIONS --safe --without-K #-}
-- The power-sum hypothesis of `Curves.SharpTraceHyperelliptic` for every r.
--
-- `Matrix.QuadraticLSeries.L-powerSum-divisor M r` needs r < M. For L with Lcoeff n = 0 above degree M and
-- Lcoeff 0 = 1, `Matrix.PowerSumTruncation` moves the identity from a large truncation M′ ≥ max (M, r + 1) to M.
-- Hence, given the point-count identity A_r = q^(r+1) + Sdiv (r+1) for every r, the power sum of L at the fixed
-- truncation M equals (q^(r+1) + 1) − (A_r + 1) for every r.
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_; _≤_; _<_; _⊔_)
open import Data.Nat.Properties as ℕP using (m≤m⊔n; m≤n⊔m; n≤1+n)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)
open import Polynomial.PowerSumRecursion ℤP.+-*-commutativeRing using (powerSum)
open import Polynomial.LogDerivative ℤP.+-*-commutativeRing using (series)

module Matrix.PointCountPowerSumAll (Lcoeff Sdiv : ℕ → ℤ) (M Q : ℕ)
  (vanish : ∀ k → M < k → Lcoeff k ≡ + 0) (L0 : Lcoeff 0 ≡ + 1)
  (A : ℕ → ℕ) (count : ∀ r → + A r ≡ + (suc Q ^ suc r) ℤ.+ Sdiv (suc r))
  -- the L-series identity holds at some truncation M′ ≥ M (e.g. any M′ > r)
  (L-ps : ∀ r → ∀ M′ → r < M′ → powerSum (series (suc M′) Lcoeff) (suc r) ≡ ℤ.- Sdiv (suc r))
  where

import Matrix.PowerSumTruncation Lcoeff M vanish L0 as Trunc
import Matrix.PointCountPowerSum as PCP

power-sum-all : ∀ r →
  powerSum (series (suc M) Lcoeff) (suc r) ≡ (suc Q ^ suc r + 1) ⊖ suc (A r)
power-sum-all r = trans (sym (Trunc.powerSum-truncation M′ (m≤m⊔n M (suc r)) (suc r)))
  (PCP.power-sum-ℤ Lcoeff Sdiv M′ Q r (L-ps r M′ (m≤n⊔m M (suc r))) (A r) (count r))
  where M′ = M ⊔ suc r
