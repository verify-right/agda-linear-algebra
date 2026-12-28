{-# OPTIONS --safe --without-K #-}
-- Coordinate systems on a quotient of the columns over R = K[X]/(Xⁿ): `Algebra.CoordinateSystem` for V = Col m.
--
-- A `Sys rel ℓ` is a K-linear isomorphism from the quotient of Col m by the relation `rel` onto K^ℓ. Two systems for the
-- same relation have the same length (`dimension-unique`).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3, Theorem 3.1 and Corollary.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.CoordinateDimension {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  (n : ℕ) where

open import Algebra.TruncatedSeriesSmith K zero? inv n using (R)
open import Matrix.Base (CommutativeRing.semiring R) using (_≋_; O)
open import Matrix.QuotientRelation R using (Col; _⊞_)
open import Algebra.TruncatedSeriesMap K zero? inv n using (_⊙_)
import Algebra.CoordinateSystem K zero? inv nz1 as CoordinateSystem

module _ {m : ℕ} where
  open CoordinateSystem {V = Col m} _≋_ _⊞_ O (λ a v → v ⊙ a) (λ i j → CommutativeRing.+-identityˡ R _) public
    using (Sys; module Sys; module Derived; dimension-mono; dimension-≤; dimension-unique)
