{-# OPTIONS --safe --without-K #-}
-- The weight `Matrix.CauchyBinet.increasing-weight` of a word is 1 on increasing words and 0 on all others.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.IncreasingWeight {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Empty using (⊥-elim)
open import Data.Vec.Base using (Vec)
open import Relation.Nullary using (yes; no; ¬_)
open import Matrix.CauchyBinet CR using (increasing-weight)
open import Matrix.Determinant.Sign CR using (Increasing; increasing?)

weight-yes : ∀ {n d} (K : Vec (Fin n) d) → Increasing 0 K → increasing-weight K ≈ 1#
weight-yes K inc with increasing? 0 K
... | yes _ = refl
... | no ¬inc = ⊥-elim (¬inc inc)

weight-no : ∀ {n d} (K : Vec (Fin n) d) → ¬ Increasing 0 K → increasing-weight K ≈ 0#
weight-no K ¬inc with increasing? 0 K
... | yes inc = ⊥-elim (¬inc inc)
... | no _ = refl
