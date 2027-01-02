{-# OPTIONS --safe --without-K #-}
-- The point-count identity for the numerator of the quadratic L-series, over ℤ.
--
-- Let L = Σ_{n ≤ M} Lcoeff n Tⁿ and let Sdiv be the divisor sum of `Matrix.QuadraticLSeries`. Two facts are inputs:
--   * `L-ps`   : powerSum L (r) = −Sdiv r        (`Matrix.QuadraticLSeries.L-powerSum-divisor`),
--   * `count`  : A = qʳ + Sdiv r                 (`FiniteFieldQuadraticSum.Count.affine-count≡`),
-- with r = eg + 1, A the affine point count of y² = f(x) over F_{q^r}, and N_r = A + 1 (one point at infinity).
-- Then powerSum L r = (qʳ + 1) − N_r, the form used by `Curves.SharpTraceHyperelliptic` (hypothesis `power-sum`).
-- Reference: S. Kopparty, The Weil bounds, §4 (Newton's identities and the zeta numerator).
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _⊖_)
import Data.Integer.Properties as ℤP
import Data.Integer.Solver as ℤS
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Polynomial.PowerSumRecursion ℤP.+-*-commutativeRing using (powerSum)
open import Polynomial.LogDerivative ℤP.+-*-commutativeRing using (series)
module ℤSolver = ℤS.+-*-Solver

module Matrix.PointCountPowerSum (Lcoeff Sdiv : ℕ → ℤ) (M Q eg : ℕ)
  (L-ps : powerSum (series (suc M) Lcoeff) (suc eg) ≡ ℤ.- Sdiv (suc eg))
  (A : ℕ) (count : + A ≡ + (suc Q ^ suc eg) ℤ.+ Sdiv (suc eg))
  where

private
  qr = suc Q ^ suc eg

-- (qʳ + 1) ⊖ (A + 1) = qʳ − A = −s, where A = qʳ + s.
⊖-eq : ∀ s → + A ≡ + qr ℤ.+ s → ℤ.- s ≡ (qr + 1) ⊖ suc A
⊖-eq s h = trans (subst (λ a → ℤ.- s ≡ (+ qr ℤ.+ + 1) ℤ.+ ℤ.- (+ 1 ℤ.+ a)) (sym h) identity)
  (trans (cong₂ ℤ._+_ (sym (ℤP.pos-+ qr 1)) (cong ℤ.-_ (sym (ℤP.pos-+ 1 A)))) (ℤP.m-n≡m⊖n (qr + 1) (suc A)))
  where
  open ℤSolver
  identity : ℤ.- s ≡ (+ qr ℤ.+ + 1) ℤ.+ ℤ.- (+ 1 ℤ.+ (+ qr ℤ.+ s))
  identity = solve 2 (λ k s → :- s := (k :+ con (+ 1)) :+ :- (con (+ 1) :+ (k :+ s))) refl (+ qr) s

power-sum-ℤ : powerSum (series (suc M) Lcoeff) (suc eg) ≡ (suc Q ^ suc eg + 1) ⊖ suc A
power-sum-ℤ = trans L-ps (⊖-eq (Sdiv (suc eg)) count)
