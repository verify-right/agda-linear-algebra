{-# OPTIONS --safe --without-K #-}
-- The exact defect law `target + corr ≡ outer + source` of one composable pair and its consequences.
-- Instances and clients: `Arithmetic.DefectExactLaw`.
module Arithmetic.DefectExactLawCore where

open import Data.Nat.Base using (ℕ; _+_; _≤_)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

record ExactLaw (target corr outer source : ℕ) : Set where
  field exact : target + corr ≡ outer + source

  subadditive : target ≤ outer + source
  subadditive = PE.subst (target ≤_) exact (N.m≤m+n target corr)

  additive⇒zero : target ≡ outer + source → corr ≡ 0
  additive⇒zero e = N.+-cancelˡ-≡ target corr 0
    (PE.trans exact (PE.trans (PE.sym e) (PE.sym (N.+-identityʳ target))))

  zero⇒additive : corr ≡ 0 → target ≡ outer + source
  zero⇒additive z = PE.trans (PE.sym (N.+-identityʳ target)) (PE.trans (PE.cong (target +_) (PE.sym z)) exact)

open ExactLaw public

-- Zero correction: an additive defect is an exact law.
additive : ∀ {target outer source} → target ≡ outer + source → ExactLaw target 0 outer source
additive e = record { exact = PE.trans (N.+-identityʳ _) e }

