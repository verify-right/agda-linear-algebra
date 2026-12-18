{-# OPTIONS --safe --without-K #-}
-- The cocycle condition for finite cyclic descent.
--
-- Let σ be a ring endomorphism with σ^d = id, and F_A(x) = A·σ(x) the
-- semilinear map of A. Then
--   F_A^d = id   ⟺   A·σ(A)·…·σ^(d−1)(A) = I            (`cocycle`, `from-cocycle`),
-- the explicit cocycle condition: the d-th iterate matrix is the identity.
-- The condition is what descent needs, and invertibility of A does not
-- imply it: `Semilinear.CocycleF4` exhibits an invertible A over 𝔽₄ with
-- σ(x) = x² and A·σ(A) ≠ I.
--
-- This module proves only the matrix equivalence. The trace step of descent
-- — every vector is a fixed-field combination of F-fixed vectors — is
-- `Algebra.FrobeniusDescent` and `Algebra.FrobeniusDescentExact` in
-- agda-tensor-geometry, built on `LinearAlgebra.OrbitBasis` here. Those
-- modules are not imported: agda-tensor-geometry depends on this library,
-- so the combined statement belongs there, not here.
-- Reference: J.-P. Serre, Local Fields, Ch. X, §1 (H¹ of a cyclic group and
--   the cocycle condition); Hilbert's Theorem 90 is the statement that every
--   such cocycle is a coboundary A = B⁻¹·σ(B), which is not proved here.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Semilinear.Cocycle {c ℓ} (R : CommutativeRing c ℓ)
  (σ : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing R) σ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open CommutativeRing R
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-identityʳ; ·-identityˡ)
open import Semilinear.Matrix R σ hom using (σM; σⁿ; pow; iterateF; iterate; apply)

private
  variable n p : ℕ

-- Scalar iteration of σ.
iter : ℕ → Carrier → Carrier
iter zero x = x
iter (suc t) x = σ (iter t x)

-- Entrywise iteration is scalar iteration.
σⁿ-entry : ∀ t (x : Matrix n p) i j → σⁿ t x i j ≈ iter t (x i j)
σⁿ-entry zero x i j = refl
σⁿ-entry (suc t) x i j = σ-cong (σⁿ-entry t x i j)
  where open IsRingHomomorphism hom using () renaming (⟦⟧-cong to σ-cong)

module _ (d : ℕ) (σ-period : ∀ x → iter d x ≈ x) where

  σⁿ-id : (x : Matrix n p) → σⁿ d x ≋ x
  σⁿ-id x i j = trans (σⁿ-entry d x i j) (σ-period (x i j))

  -- F^d = id forces the cocycle condition: evaluate at the identity matrix.
  cocycle : (A : Matrix n n) → (∀ (x : Matrix n n) → iterateF A d x ≋ x) → pow A d ≋ I
  cocycle A h = ≋-trans (≋-sym (≋-trans (iterate A d I) (≋-trans (·-cong (≋-refl {A = pow A d}) (σⁿ-id I)) (·-identityʳ (pow A d))))) (h I)

  -- The cocycle condition gives F^d = id.
  from-cocycle : (A : Matrix n n) → pow A d ≋ I → ∀ (x : Matrix n p) → iterateF A d x ≋ x
  from-cocycle A e x = ≋-trans (iterate A d x)
    (≋-trans (·-cong e (σⁿ-id x)) (·-identityˡ x))
