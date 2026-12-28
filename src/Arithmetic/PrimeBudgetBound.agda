{-# OPTIONS --safe --without-K #-}
-- Chebyshev's principle in scalar form: if the distinct primes p₁,…,p_k satisfy
-- p_i^{v_i} ∣ n for a nonzero integer n, then ∏ p_i^{v_i} ≤ |n|.
-- Proof: the prime powers are pairwise coprime, so their product divides n
-- (`Arithmetic.PrimeBudget.combine-listed`), and a divisor of a nonzero number is at most that number.
-- Source: T. Eto, "Reading OpenAI's proof of the extended Riemann hypothesis", §3.1, eq. (1).
-- Primes are listed as in `Arithmetic.PrimeBudget`: q stands for the prime `base q = q + 2`.
module Arithmetic.PrimeBudgetBound where

open import Data.Nat.Base using (ℕ; suc; _≤_; _^_; NonZero)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; ∣-trans; ∣⇒≤)
open import Data.Integer.Base using (ℤ; ∣_∣; +_; -[1+_])
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Arithmetic.PrimeBudget using (base; Primes; budget; combine-listed)

-- The product of the listed prime powers is at most any positive multiple of it.
budget-≤ : ∀ {d qs} e → .{{NonZero d}} → Primes qs → Unique qs →
  All (λ q → base q ^ e q ∣ d) qs → budget e qs ≤ d
budget-≤ e ps us hs = ∣⇒≤ (combine-listed e ps us hs)

-- Chebyshev's principle for a nonzero integer n.
chebyshev : ∀ {n : ℤ} {qs} e → n ≢ + 0 → Primes qs → Unique qs →
  All (λ q → base q ^ e q ∣ ∣ n ∣) qs → budget e qs ≤ ∣ n ∣
chebyshev {n} e ne ps us hs = budget-≤ {∣ n ∣} e {{nz n ne}} ps us hs
  where
  nz : ∀ n → n ≢ + 0 → NonZero ∣ n ∣
  nz (+ 0) ne = ⊥-elim (ne refl)
  nz (+ suc k) ne = _
  nz (-[1+ k ]) ne = _
