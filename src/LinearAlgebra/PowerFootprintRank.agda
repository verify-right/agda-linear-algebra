{-# OPTIONS --safe --without-K #-}
-- Exact rank of the k-variable jet map, for any degree bound K and jet order N (no K ≤ s·N assumption).
-- Data as in `LinearAlgebra.PowerFootprint`: J ≋ Φ·U, Φ level-triangular (levels ℓ) with injective diagonal blocks
-- below N, Uᵀ and Uiᵀ degree-triangular (degrees δ), U and Ui inverse on both sides.
-- Footprint: F = { κ : δ^⊗k κ < K and ℓ^⊗k κ < N }.  On arrays v supported on total degree < K and jet rows of total
-- order < N, the jet map J^⊗k has the columns Φ^⊗k(·,κ), κ ∈ F, as a basis of its image:
--   * `spanning`:      J^⊗k v = Σ_{κ∈F} Φ^⊗k(·,κ) · (U^⊗k v)_κ on those rows;
--   * `realisation`:   for δκ < K, the array Ui^⊗k(·,κ) has total degree < K and jets Φ^⊗k(·,κ);
--   * `independence`:  a combination of the columns with level < N that vanishes on rows of level < N is zero
--                      (`LevelTriangularPower.power-injective-below`).
-- The two-variable special case is `Arithmetic.MultiplicityFootprint` (`jets-footprint`, `footprint-column`,
-- `footprint-independent`) in agda-tensor-geometry.
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.PowerFootprintRank {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; 0#; refl; sym; trans; semiring; commutativeSemiring; zeroʳ; zeroˡ; *-cong)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ; delta-right; ≋-sym; ≋-trans)
open import Matrix.Kronecker commutativeSemiring using (power; power-mul; power-transpose; power-cong)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import LinearAlgebra.LevelTriangularPower R using (powerLevel; power-triangular; power-injective-below)
open import LinearAlgebra.PowerFootprint R using (mulVec; assoc-vec; power-I; sum-zeros)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no)

module Rank {m : ℕ} (ℓ δ : Fin m → ℕ) (Φ U Ui J : Matrix m m) (N K : ℕ)
         (tΦ : Triangular Φ ℓ) (dΦ : ∀ L → L < N → DiagonalInjective Φ ℓ L)
         (tU : Triangular (U ᵀ) δ) (tUi : Triangular (Ui ᵀ) δ)
         (JΦU : J ≋ Φ · U) (UUi : U · Ui ≋ I) (k : ℕ) where

  private
    Uk = power k U
    Uik = power k Ui
    Φk = power k Φ
    Jk = power k J
    Δ = powerLevel δ k
    Λ = powerLevel ℓ k

    JΦUk : Jk ≋ Φk · Uk
    JΦUk = ≋-trans (power-cong k JΦU) (power-mul k Φ U)

    jets-via-U : ∀ (v : Fin (m ^ k) → Carrier) ρ → mulVec Jk v ρ ≈ sum (λ κ → Φk ρ κ * mulVec Uk v κ)
    jets-via-U v ρ = sym (trans (assoc-vec Φk Uk v ρ) (sum-cong-≋ {m ^ k} (λ j → *-cong (≋-sym JΦUk ρ j) refl)))

  -- Coordinates restricted to the footprint.
  footprint-coordinates : (Fin (m ^ k) → Carrier) → Fin (m ^ k) → Carrier
  footprint-coordinates v κ with Δ κ NP.<? K | Λ κ NP.<? N
  ... | yes _ | yes _ = mulVec Uk v κ
  ... | _ | _ = 0#

  spanning : ∀ (v : Fin (m ^ k) → Carrier) → (∀ e → K ≤ Δ e → v e ≈ 0#) → ∀ ρ → Λ ρ < N →
    mulVec Jk v ρ ≈ sum (λ κ → Φk ρ κ * footprint-coordinates v κ)
  spanning v supp ρ lt = trans (jets-via-U v ρ) (sum-cong-≋ {m ^ k} term)
    where
    tUk : ∀ e κ → Δ e < Δ κ → Uk κ e ≈ 0#
    tUk e κ l = trans (sym (power-transpose k U e κ)) (power-triangular δ (U ᵀ) k tU e κ l)
    high : ∀ κ → K ≤ Δ κ → mulVec Uk v κ ≈ 0#
    high κ K≤ = sum-zeros _ (λ j → one j)
      where
      one : ∀ j → Uk κ j * v j ≈ 0#
      one j with K NP.≤? Δ j
      ... | yes ge = trans (*-cong refl (supp j ge)) (zeroʳ _)
      ... | no ng = trans (*-cong (tUk j κ (NP.<-≤-trans (NP.≰⇒> ng) K≤)) refl) (zeroˡ _)
    term : ∀ κ → Φk ρ κ * mulVec Uk v κ ≈ Φk ρ κ * footprint-coordinates v κ
    term κ with Δ κ NP.<? K | Λ κ NP.<? N
    ... | yes _ | yes _ = refl
    ... | no ¬d | _ = *-cong refl (high κ (NP.≮⇒≥ ¬d))
    ... | yes _ | no ¬l = trans (*-cong (power-triangular ℓ Φ k tΦ ρ κ (NP.<-≤-trans lt (NP.≮⇒≥ ¬l))) refl)
                            (trans (zeroˡ _) (sym (zeroʳ _)))

  realisation : ∀ κ → Δ κ < K →
    (∀ e → K ≤ Δ e → Uik e κ ≈ 0#) × (∀ ρ → mulVec Jk (λ e → Uik e κ) ρ ≈ Φk ρ κ)
  realisation κ lt = support , jets
    where
    support : ∀ e → K ≤ Δ e → Uik e κ ≈ 0#
    support e K≤ = trans (sym (power-transpose k Ui κ e)) (power-triangular δ (Ui ᵀ) k tUi κ e (NP.<-≤-trans lt K≤))
    UkUik : Uk · Uik ≋ I
    UkUik = ≋-trans (≋-sym (power-mul k U Ui)) (≋-trans (power-cong k UUi) (power-I k))
    jets : ∀ ρ → mulVec Jk (λ e → Uik e κ) ρ ≈ Φk ρ κ
    jets ρ = trans (jets-via-U (λ e → Uik e κ) ρ)
      (trans (sum-cong-≋ {m ^ k} (λ j → *-cong refl (UkUik j κ))) (delta-right κ (Φk ρ)))

  independence : ∀ (w : Fin (m ^ k) → Carrier) → (∀ ρ → Λ ρ < N → sum (λ κ → Φk ρ κ * w κ) ≈ 0#) →
    ∀ κ → Λ κ < N → w κ ≈ 0#
  independence = power-injective-below ℓ Φ k tΦ N dΦ
