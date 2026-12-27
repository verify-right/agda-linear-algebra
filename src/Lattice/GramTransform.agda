{-# OPTIONS --safe --without-K #-}
-- Gram determinant under a change of generating family.
--
-- Let b₀,…,b_{k−1} be vectors and M a k × k matrix. Put aᵢ = Σⱼ Mᵢⱼ·bⱼ (`comb M b`). Then
--     gram a = M · gram b · Mᵀ,        det (gram a) = (det M)² · det (gram b)        (`gram-comb`, `det-gram-comb`).
-- With M integral of nonzero determinant this relates a lattice to a sublattice of finite index s = |det M|:
-- the Gram determinant of the sublattice is s² times that of the lattice.
-- Proof: bilinearity of the form, symmetry, `det-mul` and `det-transpose`; no division is used.
-- Reference: standard; e.g. J. W. S. Cassels, An Introduction to the Geometry of Numbers, Ch. I, §2 (index and determinant).
open import Algebra.Bundles using (CommutativeRing)
import Lattice.GramSchmidt as GS
module Lattice.GramTransform {r ℓ} (R : CommutativeRing r ℓ) (D : GS.Division R)
  {v} {V : Set v} (F : GS.Form R V) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _ᵀ; sum; sum-cong-≋)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.Determinant.Transpose R using (det-transpose)
open GS.Form F
open import Lattice.GramDeterminantProduct R D F using (gram)

-- aᵢ = Σⱼ Mᵢⱼ·bⱼ.
comb : ∀ {k} → Matrix k k → (Fin k → V) → Fin k → V
comb M b i = vsum (λ j → M i j ⊙ b j)

comb-left : ∀ {k} (M : Matrix k k) (b : Fin k → V) i w →
  ⟨ comb M b i , w ⟩ ≈ sum (λ j → M i j * ⟨ b j , w ⟩)
comb-left {k} M b i w = trans (vsum-form (λ j → M i j ⊙ b j) w) (sum-cong-≋ {k} (λ j → scale (M i j) (b j) w))

-- Entrywise: gram a = M · (gram b · Mᵀ).
gram-comb : ∀ {k} (M : Matrix k k) (b : Fin k → V) →
  ∀ i l → gram (comb M b) i l ≈ (M · (gram b · M ᵀ)) i l
gram-comb {k} M b i l = trans (comb-left M b i (comb M b l)) (sum-cong-≋ {k} term)
  where
  term : ∀ j → M i j * ⟨ b j , comb M b l ⟩ ≈ M i j * sum (λ p → ⟨ b j , b p ⟩ * M l p)
  term j = *-congˡ (trans (symmetric (b j) (comb M b l))
    (trans (comb-left M b l (b j)) (sum-cong-≋ {k} (λ p → trans (*-congˡ (symmetric (b p) (b j))) (*-comm _ _)))))

det-gram-comb : ∀ {k} (M : Matrix k k) (b : Fin k → V) →
  det (gram (comb M b)) ≈ det M * det M * det (gram b)
det-gram-comb {k} M b = begin
  det (gram (comb M b))                     ≈⟨ det-cong {M = gram (comb M b)} (gram-comb M b) ⟩
  det (M · (gram b · M ᵀ))                  ≈⟨ det-mul M _ ⟩
  det M * det (gram b · M ᵀ)                ≈⟨ *-congˡ (det-mul (gram b) (M ᵀ)) ⟩
  det M * (det (gram b) * det (M ᵀ))        ≈⟨ *-congˡ (*-congˡ (det-transpose M)) ⟩
  det M * (det (gram b) * det M)            ≈⟨ *-congˡ (*-comm _ _) ⟩
  det M * (det M * det (gram b))            ≈⟨ sym (*-assoc _ _ _) ⟩
  det M * det M * det (gram b)              ∎
