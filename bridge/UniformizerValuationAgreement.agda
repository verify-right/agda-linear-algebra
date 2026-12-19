{-# OPTIONS --safe --without-K #-}
-- The ℤ instance of `Algebra.UniformizerValuation` computes the same
-- valuation as `NumberTheory.IntegerValuation` (agda-number-theory).
-- Both satisfy n = πᵉ·u, π ∤ u; the exponent is unique (`exponent-unique`).
-- Needs both libraries on the include path; kept out of `src` because
-- agda-linear-algebra does not depend on agda-number-theory.
open import Data.Nat.Base as ℕ using (ℕ; suc; ≢-nonZero⁻¹)
import Data.Nat.Primality as Pr
open import Data.Integer.Base as ℤ using (ℤ; +_; +0; _^_; sign; _◃_; NonZero)
import Data.Integer.Properties as ℤP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
module UniformizerValuationAgreement (q : ℕ) (pp : Pr.Prime (suc (suc q))) where

import NumberTheory.IntegerValuation q as IV
import NumberTheory.Valuation q as NV
import Algebra.UniformizerValuation as UVM
module UV = UVM ℤP.+-*-commutativeRing
import Algebra.UniformizerValuationInteger q pp as Z

private p = suc (suc q)

πpow≡^ : ∀ k → UV.πpow Z.ℤ-uniformizer k ≡ (+ p) ^ k
πpow≡^ ℕ.zero = refl
πpow≡^ (suc k) = P.cong (+ p ℤ.*_) (πpow≡^ k)

-- Agreement, for every nonzero integer.
agree : ∀ n (nz : NonZero n) →
  IV.valuation n {{nz}} ≡ UV.valuation Z.ℤ-uniformizer n (λ n≡0 → ℕ.≢-nonZero⁻¹ ℤ.∣ n ∣ {{nz}} (P.cong ℤ.∣_∣ n≡0))
agree n nz = UV.exponent-unique Z.ℤ-uniformizer
  {u = sign n ◃ NV.unit (NV.factorize ℤ.∣ n ∣ {{nz}})} {v = UV.unit F}
  (λ d → IV.coprime n {{nz}} (Z.from d)) (UV.coprime F) eqs
  where
  n≢0 : ¬ (n ≡ +0)
  n≢0 n≡0 = ℕ.≢-nonZero⁻¹ ℤ.∣ n ∣ {{nz}} (P.cong ℤ.∣_∣ n≡0)
  F = UV.factorize Z.ℤ-uniformizer n n≢0
  eqs : UV.πpow Z.ℤ-uniformizer (IV.valuation n {{nz}}) ℤ.* (sign n ◃ NV.unit (NV.factorize ℤ.∣ n ∣ {{nz}}))
      ≡ UV.πpow Z.ℤ-uniformizer (UV.exponent F) ℤ.* UV.unit F
  eqs = P.trans (P.cong (λ w → w ℤ.* (sign n ◃ NV.unit (NV.factorize ℤ.∣ n ∣ {{nz}}))) (πpow≡^ (IV.valuation n {{nz}})))
          (P.trans (P.sym (IV.equation n {{nz}})) (UV.equation F))
