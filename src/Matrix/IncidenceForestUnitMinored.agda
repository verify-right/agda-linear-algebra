{-# OPTIONS --safe --without-K #-}
-- Unoriented incidence matrices of forests are unit-minored over every ring receiving ℤ.
-- Combines `Matrix.IncidenceForestMinors.forest-minors` with `Matrix.IncidenceUnitMinored.unit-minored-of-small`.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Integer.Base using (ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.IncidenceForestUnitMinored {b ℓb} (S : CommutativeRing b ℓb) (f : ℤ → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing +-*-commutativeRing) (CommutativeRing.rawRing S) f)
  {m n : ℕ} (src dst : Fin n → Fin m) where

open import Matrix.IncidenceForest src dst using (PeelTo; Empty)
open import Matrix.IncidenceForestMinors src dst using (All; forest-minors)
open import Matrix.IncidenceUnoriented using (unoriented)
open import Matrix.IncidenceUnitMinored S f hom using (unit-minored-of-small)
open import Matrix.UnitMinorInverse S using (UnitMinored)

forest-unit-minored : ∀ {b} → PeelTo All b → Empty b → UnitMinored (λ i j → f (unoriented src dst i j))
forest-unit-minored p z = unit-minored-of-small (unoriented src dst) (forest-minors p z)
