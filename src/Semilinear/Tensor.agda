{-# OPTIONS --safe --without-K #-}
-- Tensor products and direct sums of semilinear maps.
--
-- For a ring endomorphism σ, applied entrywise to matrices:
--   * σ(A ⊗ B) = σ(A) ⊗ σ(B)                       (`σM-⊗`),
--   * σ(A ⊕ B) = σ(A) ⊕ σ(B)                       (`σM-⊕`),
-- so the iterates of a tensor product and of a direct sum are the tensor
-- product and the direct sum of the iterates:
--   * (A ⊗ B)ₙ = Aₙ ⊗ Bₙ                            (`pow-⊗`),
--   * (A ⊕ B)ₙ = Aₙ ⊕ Bₙ                            (`pow-⊕`).
-- Hence F_{A⊗B} = F_A ⊗ F_B and F_{A⊕B} = F_A ⊕ F_B are compatible with
-- iteration: the semilinear structure is monoidal for ⊗ and additive for ⊕.
-- `Matrix.BlockSum` supplies ⊕ and `Matrix.Kronecker` supplies ⊗.
-- Reference: N. Bourbaki, Algebra I, Ch. II, §3 (tensor products and
--   direct sums of modules and their matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Semilinear.Tensor {c ℓ} (R : CommutativeRing c ℓ)
  (σ : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing R) σ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (combine)
open CommutativeRing R
open IsRingHomomorphism hom using (*-homo; +-homo; 0#-homo) renaming (⟦⟧-cong to σ-cong)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-trans; ≋-sym)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; by-pairs; mixed-product)
open import Matrix.Base semiring using (·-cong)
open import Matrix.BlockSum semiring using (_⊕_; ⊕-map; ⊕-·; ⊕-I)
open import Semilinear.Matrix R σ hom using (σM; σM-·; pow)

private
  variable m n p q : ℕ

------------------------------------------------------------------------
-- Tensor products.

σM-⊗ : (A : Matrix m n) (B : Matrix p q) → σM (A ⊗ B) ≋ σM A ⊗ σM B
σM-⊗ {m} {n} {p} {q} A B = by-pairs {m} {n} {p} {q} λ i j k l → begin
  σ ((A ⊗ B) (combine i k) (combine j l))
    ≈⟨ σ-cong (reflexive (entry A B i j k l)) ⟩
  σ (A i j * B k l)
    ≈⟨ *-homo (A i j) (B k l) ⟩
  σ (A i j) * σ (B k l)
    ≈⟨ reflexive (entry (σM A) (σM B) i j k l) ⟨
  (σM A ⊗ σM B) (combine i k) (combine j l)  ∎

pow-⊗ : (A : Matrix n n) (B : Matrix q q) (t : ℕ) → pow (A ⊗ B) t ≋ pow A t ⊗ pow B t
pow-⊗ {n} {q} A B zero = ≋-sym (identity-⊗)
  where
  open import Matrix.Kronecker commutativeSemiring using (identity)
  identity-⊗ = identity {n} {q}
pow-⊗ A B (suc t) = ≋-trans
  (Matrix.Base.·-cong semiring (≋-refl {A = A ⊗ B}) (≋-trans (σM-cong′ (pow-⊗ A B t)) (σM-⊗ (pow A t) (pow B t))))
  (mixed-product A B (σM (pow A t)) (σM (pow B t)))
  where
  import Matrix.Base
  σM-cong′ : ∀ {m n} {X Y : Matrix m n} → X ≋ Y → σM X ≋ σM Y
  σM-cong′ e i j = σ-cong (e i j)

------------------------------------------------------------------------
-- Direct sums (block diagonal matrices).

σM-⊕ : (A : Matrix m n) (B : Matrix p q) → σM (A ⊕ B) ≋ σM A ⊕ σM B
σM-⊕ = ⊕-map σ 0#-homo

pow-⊕ : ∀ {n q} (A : Matrix n n) (B : Matrix q q) (t : ℕ) → pow (A ⊕ B) t ≋ pow A t ⊕ pow B t
pow-⊕ {n} {q} A B zero = ≋-sym (⊕-I {n} {q})
pow-⊕ A B (suc t) = ≋-trans
  (·-cong (≋-refl {A = A ⊕ B}) (≋-trans (σM-cong₂ (pow-⊕ A B t)) (σM-⊕ (pow A t) (pow B t))))
  (⊕-· A B (σM (pow A t)) (σM (pow B t)))
  where
  σM-cong₂ : ∀ {m n} {X Y : Matrix m n} → X ≋ Y → σM X ≋ σM Y
  σM-cong₂ e i j = σ-cong (e i j)
