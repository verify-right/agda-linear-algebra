{-# OPTIONS --safe --without-K #-}
-- Linear systems over finitely presented modules reduce to linear systems over matrices
-- (Posur, "A constructive approach to Freyd categories", arXiv:1712.03492v1, Theorem 6.3).
--
-- The equation solved here is the two-sided one-unknown equation
--     β ∘ X ∘ α ≈P γ          with  α : A → B,  X : B → C (unknown),  β : C → D,  γ : A → D.
-- A solution is a map X of presentations, so it carries a datum, a respecting witness and the slack of `≈P`.
-- `Reduced` names those three as unknown *matrices* and states the three equations they satisfy:
--     ρ B · x ≋ w · ρ C                                   (x is a map of presentations, witnessed by w)
--     (datum α · x · datum β) ⊞ (z · ρ D) ≋ datum γ ⊞ (z′ · ρ D)   (the equation, modulo relations of D).
-- `to` and `from` are mutually inverse on the nose, so `solution⇔reduced` is an equivalence of solution sets.
--
-- Two consequences, and the correction they make to our earlier reading of this theorem:
--   * the reduction assumes **nothing** about the base category — no weak kernels, no decidability. The witness and
--     the slack simply become unknowns. Roadmap question Q-B asked which weak-kernel hypotheses the reduction needs;
--     the answer is none, and what needs hypotheses is the *solver* for the reduced matrix system.
--   * `decide` transfers any decision procedure for the reduced system to the original equation. Over ℤ the reduced
--     system is decided by `Integer.Division`; over a field by elimination.
--
-- Multi-equation and multi-unknown systems are the same translation applied blockwise: stacking equations is stacking
-- the matrices `datum γ`, and that is already how `Matrix.BlockCat` presents several rows at once.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.LinearSystem {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (map′)
open import Matrix.Base semiring using (Matrix; _·_; _≋_)
open import Freyd.Presentation semiring using (Obj; Map; map; _∘_; _≈P_; equal; _⊞_; ⊞-cong)
open Obj
open Map

module _ {A B C D : Obj} (α : Map A B) (β : Map C D) (γ : Map A D) where

  Solution : Set _
  Solution = Σ (Map B C) λ X → (β ∘ (X ∘ α)) ≈P γ

  -- The same data with the witness and the slack as unknown matrices.
  Reduced : Set _
  Reduced = Σ (Matrix (gen B) (gen C)) λ x →
            Σ (Matrix (rel B) (rel C)) λ w →
            Σ (Matrix (gen A) (rel D)) λ z →
            Σ (Matrix (gen A) (rel D)) λ z′ →
            ((ρ B · x) ≋ (w · ρ C)) ×
            ((((datum α · x) · datum β) ⊞ (z · ρ D)) ≋ ((datum γ) ⊞ (z′ · ρ D)))

  -- The translation is an unpacking: datum (β ∘ (X ∘ α)) is (datum α · datum X) · datum β on the nose, so no
  -- associativity or congruence step is needed in either direction.

  to : Solution → Reduced
  to (X , equal h h′ e) = datum X , witness X , h , h′ , respects X , e

  from : Reduced → Solution
  from (x , w , z , z′ , well , e) = map x w well , equal z z′ e

  solution⇔reduced : Solution ⇔ Reduced
  solution⇔reduced = mk⇔ to from

  decide : Dec Reduced → Dec Solution
  decide = map′ from to
