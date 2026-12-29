{-# OPTIONS --safe --without-K #-}
-- A nonzero minor of a product with a unit-minor factor gives a left inverse on the same columns.
--
-- Call A : r × k unit-minored if every d × d minor of A is 0 or a unit (a totally unimodular matrix over ℤ,
-- such as an oriented incidence matrix, is unit-minored over any ring with 0 ≠ 1 mapped from ℤ).
-- Suppose zero is decidable in R, L : d × r and minor (L · A) (allFin d) K ≠ 0.  Then
--   * some d-word J has minor A J K a unit (`unit-minor`): extract a nonzero minor
--     (`Matrix.MinorExtraction.extract-minor` with q = 0) and use that it is 0 or a unit;
--   * the r × d matrix A restricted to the columns K has an integral left inverse (`left-inverse`):
--     u ⋆ (coadj M · rowsAt J), where M is the d × d submatrix on J and K and u inverts det M
--     (`Matrix.CoAdjugate.selected-left-inverse`).
-- For a non-unit minor no such inverse is claimed: A = [2] over ℤ₍₂₎ has the nonzero minor 2 and no left inverse.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.UnitMinorInverse {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup; allFin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I)
open import Matrix.Compound R using (Word; minor; minor-det)
open import Matrix.Determinant R using (det; det-cong)
open import Matrix.GramProjector R using (_⋆_; ·-⋆ʳ)
open import Matrix.CoAdjugate R using (coadj; rows; selected-left-inverse)
open import Matrix.MinorExtraction R using (_∣_; extract-minor)
import Matrix.Selection semiring as Sel

private variable r k d : ℕ

Unit : Carrier → Set (c ⊔ ℓ)
Unit x = Σ[ u ∈ Carrier ] u * x ≈ 1#

UnitMinored : Matrix r k → Set (c ⊔ ℓ)
UnitMinored {r} {k} A = ∀ {d} (J : Word r d) (K : Word k d) → minor A J K ≈ 0# ⊎ Unit (minor A J K)

module _ (zero? : ∀ x → Dec (x ≈ 0#)) where

  zero-dvd? : ∀ x → Dec (0# ∣ x)
  zero-dvd? x with zero? x
  ... | yes z = yes (0# , trans z (sym (zeroˡ 0#)))
  ... | no nz = no (λ { (y , e) → nz (trans e (zeroˡ y)) })

  unit-minor : (A : Matrix r k) → UnitMinored A → (L : Matrix d r) (K : Word k d) →
    ¬ minor (L · A) (allFin d) K ≈ 0# → Σ[ J ∈ Word r d ] Unit (minor A J K)
  unit-minor {d = d} A um L K nz with extract-minor 0# zero-dvd? L A (allFin d) K (λ { (y , e) → nz (trans e (zeroˡ y)) })
  ... | J , nd with um J K
  ...   | inj₁ z = ⊥-elim (nd (0# , trans z (sym (zeroˡ 0#))))
  ...   | inj₂ u = J , u

  -- The r × d matrix of the columns K of A has a left inverse.
  left-inverse : (A : Matrix r k) → UnitMinored A → (L : Matrix d r) (K : Word k d) →
    ¬ minor (L · A) (allFin d) K ≈ 0# → Σ[ N ∈ Matrix d r ] N · (A · Sel.colsAt (lookup K)) ≋ I
  left-inverse {d = d} A um L K nz with unit-minor A um L K nz
  ... | J , (u , uJ) = u ⋆ (coadj M · Sel.rowsAt (lookup J)) , proof
    where
    C : Matrix _ d
    C = A · Sel.colsAt (lookup K)
    M : Matrix d d
    M = rows C (lookup J)
    detM : det M ≈ minor A J K
    detM = trans (det-cong {M = M} {N = λ a b → A (lookup J a) (lookup K b)} (λ a b → Sel.select-cols A (lookup K) (lookup J a) b))
             (sym (minor-det A J K))
    proof : (u ⋆ (coadj M · Sel.rowsAt (lookup J))) · C ≋ I
    proof i j = trans (·-⋆ʳ u (coadj M · Sel.rowsAt (lookup J)) C i j)
      (trans (*-congˡ (selected-left-inverse C (lookup J) i j))
        (trans (sym (*-assoc u (det M) _))
          (trans (*-congʳ (trans (*-congˡ detM) uJ)) (*-identityˡ _))))
