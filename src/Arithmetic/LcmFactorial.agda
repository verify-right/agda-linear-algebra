{-# OPTIONS --safe --without-K #-}
-- The factorial divisibility behind Nair's bound for lcm(1,…,n).
--
-- Write L t = lcm(1,…,t). For all m, N:
--
--   (m + N + 1)! divides m! · N! · L(m + N + 1).                                   (`beta-divides`)
--
-- Reading: the Beta integral B(m+1, N+1) = ∫₀¹ x^m (1−x)^N dx equals m! N! / (m+N+1)!, and L(m+N+1)·B is
-- an integer because x^m(1−x)^N has integer coefficients and L(m+N+1) clears the denominators 1/(j+1), j ≤ m+N.
-- The proof avoids integrals and rational numbers: induction on N with the identity
--   m! (N+1)! = (m+N+2) · m! N! − (m+1)! N!,      i.e. B(m, N+1) = B(m, N) − B(m+1, N),
-- using L t ∣ L (t+1). Base case N = 0: (m+1) ∣ L(m+1).
--
-- Source: M. Nair, "On Chebyshev-type inequalities for primes", Amer. Math. Monthly 89 (1982) 126–129
-- (the integral ∫₀¹ x^m (1−x)^N dx). The recursion on N is the Pascal-type recursion of the Beta function,
-- standard (Whittaker–Watson §12.4); this module states the integral-free form.
module Arithmetic.LcmFactorial where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _!; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; *-monoʳ-∣; ∣m+n∣m⇒∣n; m∣m*n; ∣-refl; n∣m*n)
open import Data.Nat.LCM using (lcm; m∣lcm[m,n]; n∣lcm[m,n])
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver

-- lcm(1,…,t).
L : ℕ → ℕ
L zero = 1
L (suc t) = lcm (suc t) (L t)

L-step : ∀ t → L t ∣ L (suc t)
L-step t = n∣lcm[m,n] (suc t) (L t)

L-self : ∀ t → suc t ∣ L (suc t)
L-self t = m∣lcm[m,n] (suc t) (L t)

-- The step of the induction.
private
  step : ∀ m N → (suc (m + N)) ! ∣ m ! * N ! * L (suc (m + N)) →
    (suc (suc (m + N))) ! ∣ (suc m) ! * N ! * L (suc (suc (m + N))) →
    (suc (suc (m + N))) ! ∣ m ! * (suc N) ! * L (suc (suc (m + N)))
  step m N lo hi = ∣m+n∣m⇒∣n total hi
    where
    S = suc (suc (m + N))
    first : S ! ∣ S * (m ! * N ! * L S)
    first = *-monoʳ-∣ S (∣-trans lo (*-monoʳ-∣ (m ! * N !) (L-step (suc (m + N)))))
    total : S ! ∣ (suc m) ! * N ! * L S + m ! * (suc N) ! * L S
    total = P.subst (S ! ∣_) (P.sym identity) first
      where
      identity : (suc m) ! * N ! * L S + m ! * (suc N) ! * L S ≡ S * (m ! * N ! * L S)
      identity = solve 5 (λ a b l m N → ((con 1 :+ m) :* a) :* b :* l :+ a :* ((con 1 :+ N) :* b) :* l
                                        := (con 2 :+ (m :+ N)) :* (a :* b :* l)) refl (m !) (N !) (L S) m N

beta-divides : ∀ m N → (suc (m + N)) ! ∣ m ! * N ! * L (suc (m + N))
beta-divides m zero = P.subst₂ _∣_ (P.cong (λ x → suc x !) (P.sym (NP.+-identityʳ m)))
  (P.cong (λ x → m ! * 1 * L (suc x)) (P.sym (NP.+-identityʳ m))) (base m)
  where
  base : ∀ m → (suc m) ! ∣ m ! * 1 * L (suc m)
  base m with L-self m
  ... | divides c eq = divides c (P.trans (P.cong (λ x → m ! * 1 * x) eq)
    (solve 3 (λ a s c → a :* con 1 :* (c :* s) := c :* (s :* a)) refl (m !) (suc m) c))
beta-divides m (suc N) = P.subst₂ _∣_ (P.cong (λ x → suc x !) (P.sym (NP.+-suc m N)))
  (P.cong (λ x → m ! * suc N ! * L (suc x)) (P.sym (NP.+-suc m N)))
  (step m N (beta-divides m N) (beta-divides (suc m) N))

------------------------------------------------------------------------
-- Binomial form: (n + 1) · C(n, k) divides lcm(1,…,n+1), hence is at most lcm(1,…,n+1).

open import Data.Nat.Base using (_∸_; ≢-nonZero⁻¹)
open import Data.Nat.Properties using (_!≢0; _!*_!≢0; m+[n∸m]≡n)
open import Data.Nat.Combinatorics using (_C_; nCk≡n!/k![n-k]!; k![n∸k]!∣n!)
open import Data.Nat.DivMod using (m/n*n≡m)
open import Data.Nat.Divisibility using (*-cancelʳ-∣; ∣⇒≤; 0∣⇒≡0)
open import Data.Empty using (⊥-elim)

private
  choose-factorial : ∀ {n k} → k ≤ n → (n C k) * (k ! * (n ∸ k) !) ≡ n !
  choose-factorial {n} {k} k≤n = P.trans (P.cong (λ (x : ℕ) → x * (k ! * (n ∸ k) !)) (nCk≡n!/k![n-k]! k≤n))
    (m/n*n≡m {n !} {k ! * (n ∸ k) !} {{k !* (n ∸ k) !≢0}} (k![n∸k]!∣n! k≤n))

-- L t is positive.
L-nonzero : ∀ t → NonZero (L t)
L-nonzero zero = _
L-nonzero (suc t) = go (L t) (L-nonzero t) (lcm-divides (suc t) (L t))
  where
  open import Data.Nat.LCM using (lcm-least)
  lcm-divides : ∀ a b → lcm a b ∣ a * b
  lcm-divides a b = lcm-least (m∣m*n {a} b) (n∣m*n a {b})
  go : ∀ b → NonZero b → lcm (suc t) b ∣ suc t * b → NonZero (lcm (suc t) b)
  go b nz d with lcm (suc t) b in eq
  ... | zero = ⊥-elim (≢-nonZero⁻¹ (suc t * b) {{NP.m*n≢0 (suc t) b {{_}} {{nz}}}} (0∣⇒≡0 d))
  ... | suc x = _


-- (n+1) · C(n,k) ∣ lcm(1,…,n+1).
nair-divides : ∀ {n k} → k ≤ n → suc n * (n C k) ∣ L (suc n)
nair-divides {n} {k} k≤n = *-cancelʳ-∣ D {{k !* (n ∸ k) !≢0}} (P.subst₂ _∣_ lhs rhs main)
  where
  D = k ! * (n ∸ k) !
  main : (suc n) ! ∣ k ! * (n ∸ k) ! * L (suc n)
  main = P.subst₂ _∣_ (P.cong (λ x → (suc x) !) (m+[n∸m]≡n k≤n))
    (P.cong (λ x → k ! * (n ∸ k) ! * L (suc x)) (m+[n∸m]≡n k≤n)) (beta-divides k (n ∸ k))
  -- (n+1)! = (n+1) · (C · D)
  lhs : (suc n) ! ≡ suc n * (n C k) * D
  lhs = P.trans (P.cong (suc n *_) (P.sym (choose-factorial k≤n))) (P.sym (NP.*-assoc (suc n) (n C k) D))
  rhs : D * L (suc n) ≡ L (suc n) * D
  rhs = NP.*-comm D (L (suc n))
