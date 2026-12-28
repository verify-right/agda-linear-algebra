{-# OPTIONS --safe --without-K #-}
-- The p-adic profile of a Smith form is increasing.
--
-- A Smith derivation (`Integer.Smith`) has invariant factors d₁ ∣ d₂ ∣ ⋯ ∣ d_r, positive integers
-- (`Arithmetic.SmithType.factors-chain`). At a supplied p = q + 2, `NumberTheory.IntegerValuation`
-- computes v_p(n) for nonzero n by repeated division by p, with `valuation-dvd`: a ∣ b ⇒ v_p(a) ≤ v_p(b).
-- Hence the p-adic profile v_p(d₁), …, v_p(d_r), the exponents of the finite abelian p-group
-- ⊕ ℤ/pᵛⁱ at the p-primary part of the cokernel, is weakly increasing (`profile-increasing`). No
-- factorization of the dᵢ into primes and no primality of p is used; primality enters only for
-- multiplicativity, which is not needed here. `profile-agrees` identifies the profile with the one of
-- `Arithmetic.SmithType.AtPrime.valuations`, computed from the natural-number valuation.
-- Scope: this is the p-primary exponent list of the invariant factors. That it is the type of the cokernel
-- as a ℤ-module is the content of the module-theoretic bridge, which is a separate task.
open import Data.Nat.Base using (ℕ)
module Arithmetic.SmithPAdic (q : ℕ) where

open import Data.Nat.Base using (ℕ; suc) renaming (_≤_ to _≤ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
import Data.List.Relation.Unary.Linked as Linked
import Data.List.Relation.Unary.Linked.Properties as LP
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Divisibility.Signed using (_∣_)
import Data.Integer.Properties as ZP
open import Function.Base using (_on_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Arithmetic.SmithType using (factors; factors-chain)
import NumberTheory.IntegerValuation q as IV
import Arithmetic.SmithType
module AP = Arithmetic.SmithType.AtPrime q

-- The pivots dᵢ − 1, so that the i-th invariant factor is + suc dᵢ.
pivots : ∀ {m n} {A : Matrix m n} → Smith A → List ℕ
pivots (no-rows _) = []
pivots (no-cols _) = []
pivots (zeros _ _) = []
pivots (pivot d _ _ _ sm) = d ∷ pivots sm

factors≡ : ∀ {m n} {A : Matrix m n} (sm : Smith A) → factors sm ≡ map (λ d → + suc d) (pivots sm)
factors≡ (no-rows _) = PE.refl
factors≡ (no-cols _) = PE.refl
factors≡ (zeros _ _) = PE.refl
factors≡ (pivot d _ _ _ sm) = PE.cong (+ suc d ∷_) (factors≡ sm)

-- The p-adic exponent of the i-th invariant factor.
v : ℕ → ℕ
v d = IV.valuation (+ suc d)

profile : ∀ {m n} {A : Matrix m n} → Smith A → List ℕ
profile sm = map v (pivots sm)

pivot-chain : ∀ {m n} {A : Matrix m n} (sm : Smith A) → Linked (λ d d′ → + suc d ∣ + suc d′) (pivots sm)
pivot-chain sm = LP.map⁻ (PE.subst (Linked _∣_) (factors≡ sm) (factors-chain sm))

profile-increasing : ∀ {m n} {A : Matrix m n} (sm : Smith A) → Linked _≤ₙ_ (profile sm)
profile-increasing sm = LP.map⁺ (Linked.map (λ {d} {d′} h → IV.valuation-dvd (+ suc d) (+ suc d′) h) (pivot-chain sm))

-- The profile agrees with the exponents computed from the natural-number valuation.
profile-agrees : ∀ {m n} {A : Matrix m n} (sm : Smith A) → profile sm ≡ AP.valuations sm
profile-agrees (no-rows _) = PE.refl
profile-agrees (no-cols _) = PE.refl
profile-agrees (zeros _ _) = PE.refl
profile-agrees (pivot d _ _ _ sm) = PE.cong₂ _∷_ (IV.valuation-abs (+ suc d)) (profile-agrees sm)
