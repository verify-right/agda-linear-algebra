{-# OPTIONS --safe --without-K #-}
-- Kronecker products and powers of level-triangular matrices with injective diagonal blocks.
-- Level of a pair: ℓ (i, k) = ℓ₁ i + ℓ₂ k, for the identification Fin (m * p) ≅ Fin m × Fin p of `Matrix.Kronecker`.
--   * `⊗-triangular`: A ⊗ B is level-triangular.
--   * `⊗-diag`: its diagonal blocks are injective (from `LinearAlgebra.LevelTriangularTensor`).
--   * `power-injective-below`: for A^⊗k, vanishing of (A^⊗k v) on rows of total level below N forces v to vanish on columns of total level below N.
-- This is the k-variable form of the mixed-radix jet injectivity (`Arithmetic.MixedRadixJets` for k = 1, 2).
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.LevelTriangularPower {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroʳ; zeroˡ; *-identityˡ; +-identityʳ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; sum-combine; power)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective; level-injective-below)
open import LinearAlgebra.LevelTriangularTensor R using (tensor-injective-below)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; remQuot; combine; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as ≡

module _ {m p : ℕ} (ℓ₁ : Fin m → ℕ) (ℓ₂ : Fin p → ℕ) where

  ⊗level : Fin (m ℕ.* p) → ℕ
  ⊗level ρ = ℓ₁ (proj₁ (remQuot {m} p ρ)) ℕ.+ ℓ₂ (proj₂ (remQuot {m} p ρ))

  ⊗level-combine : ∀ i k → ⊗level (combine i k) ≡.≡ ℓ₁ i ℕ.+ ℓ₂ k
  ⊗level-combine i k = ≡.cong₂ (λ x y → ℓ₁ x ℕ.+ ℓ₂ y) (≡.cong proj₁ (FP.remQuot-combine {m} {p} i k)) (≡.cong proj₂ (FP.remQuot-combine {m} {p} i k))

  ⊗-triangular : ∀ (A : Matrix m m) (B : Matrix p p) → Triangular A ℓ₁ → Triangular B ℓ₂ → Triangular (A ⊗ B) ⊗level
  ⊗-triangular A B tA tB ρ κ lt = by (ℓ₁ i NP.<? ℓ₁ j)
    where
    i = proj₁ (remQuot {m} p ρ)
    k = proj₂ (remQuot {m} p ρ)
    j = proj₁ (remQuot {m} p κ)
    l = proj₂ (remQuot {m} p κ)
    by : Dec (ℓ₁ i < ℓ₁ j) → A i j * B k l ≈ 0#
    by (yes a) = trans (*-cong (tA i j a) refl) (zeroˡ _)
    by (no ¬a) = trans (*-cong refl (tB k l (NP.≰⇒> (λ le → NP.<⇒≱ lt (NP.+-mono-≤ (NP.≮⇒≥ ¬a) le))))) (zeroʳ _)

  ⊗-diag : ∀ (A : Matrix m m) (B : Matrix p p) → Triangular A ℓ₁ → Triangular B ℓ₂ → ∀ N →
    (∀ L → L < N → DiagonalInjective A ℓ₁ L) → (∀ L → L < N → DiagonalInjective B ℓ₂ L) →
    ∀ L → L < N → DiagonalInjective (A ⊗ B) ⊗level L
  ⊗-diag A B tA tB N dA dB L L<N w off rows κ = back
    where
    tAB = ⊗-triangular A B tA tB
    v : Fin m → Fin p → Carrier
    v j l = w (combine j l)
    L′<N : ∀ L′ → L′ < suc L → L′ < N
    L′<N L′ lt = NP.<-≤-trans lt L<N
    -- every term vanishes unless it is on the level L diagonal
    entry-eq : ∀ i k j l → (A ⊗ B) (combine i k) (combine j l) ≡.≡ A i j * B k l
    entry-eq i k j l = entry A B i j k l
    -- sums over pairs
    pair-sum : ∀ i k → sum (λ κ′ → (A ⊗ B) (combine i k) κ′ * w κ′) ≈ sum (λ j → sum (λ l → A i j * B k l * v j l))
    pair-sum i k = trans (sum-combine m {p} (λ κ′ → (A ⊗ B) (combine i k) κ′ * w κ′))
      (sum-cong-≋ {m} (λ j → sum-cong-≋ {p} (λ l → CommutativeRing.reflexive R (≡.cong (_* w (combine j l)) (entry-eq i k j l)))))
    sum-zero : ∀ {n} (f : Fin n → Carrier) → (∀ q → f q ≈ 0#) → sum f ≈ 0#
    sum-zero {zero} f z = refl
    sum-zero {suc n} f z = trans (+-cong′ (z Fin.zero) (sum-zero (λ q → f (Fin.suc q)) (λ q → z (Fin.suc q)))) (+-identityʳ 0#)
    rows′ : ∀ i k → ℓ₁ i ℕ.+ ℓ₂ k < suc L → sum (λ j → sum (λ l → A i j * B k l * v j l)) ≈ 0#
    rows′ i k lt = by (NP.<-cmp (ℓ₁ i ℕ.+ ℓ₂ k) L)
      where
      by : _ → _
      by (tri< a _ _) = sum-zero {m} _ (λ j → sum-zero {p} _ (λ l → term j l a))
        where
        term : ∀ j l → ℓ₁ i ℕ.+ ℓ₂ k < L → A i j * B k l * v j l ≈ 0#
        term j l a with ℓ₁ j ℕ.+ ℓ₂ l NP.≟ L
        ... | yes e = trans (*-cong (≡.subst (_≈ 0#) (entry-eq i k j l) (tAB (combine i k) (combine j l)
              (≡.subst₂ _<_ (≡.sym (⊗level-combine i k)) (≡.sym (≡.trans (⊗level-combine j l) e)) a))) refl) (zeroˡ _)
        ... | no ne = trans (*-cong refl (off (combine j l) (λ e → ne (≡.trans (≡.sym (⊗level-combine j l)) e)))) (zeroʳ _)
      by (tri≈ _ e _) = trans (sym (pair-sum i k)) (rows (combine i k) (≡.trans (⊗level-combine i k) e))
      by (tri> _ _ b) = ⊥-elim (NP.≤⇒≯ (NP.≤-pred lt) b)
    κ-level : ∀ j l → ℓ₁ j ℕ.+ ℓ₂ l < suc L → v j l ≈ 0#
    κ-level = tensor-injective-below A ℓ₁ B ℓ₂ tA tB (suc L) (λ L′ lt → dA L′ (L′<N L′ lt)) (λ L′ lt → dB L′ (L′<N L′ lt)) v rows′
    back : w κ ≈ 0#
    back = by (⊗level κ NP.≟ L)
      where
      by : Dec (⊗level κ ≡.≡ L) → w κ ≈ 0#
      by (no ne) = off κ ne
      by (yes e) = ≡.subst (λ z → w z ≈ 0#) (FP.combine-remQuot {m} p κ)
        (κ-level (proj₁ (remQuot {m} p κ)) (proj₂ (remQuot {m} p κ)) (NP.≤-reflexive (≡.cong suc e)))

------------------------------------------------------------------------
-- Powers A^⊗k on Fin (m ^ k) with the total level.

module _ {m : ℕ} (ℓ : Fin m → ℕ) where

  powerLevel : ∀ k → Fin (m ^ k) → ℕ
  powerLevel zero _ = 0
  powerLevel (suc k) = ⊗level ℓ (powerLevel k)

  power-triangular : ∀ (A : Matrix m m) k → Triangular A ℓ → Triangular (power k A) (powerLevel k)
  power-triangular A zero tA r q ()
  power-triangular A (suc k) tA = ⊗-triangular ℓ (powerLevel k) A (power k A) tA (power-triangular A k tA)

  power-diag : ∀ (A : Matrix m m) k → Triangular A ℓ → ∀ N → (∀ L → L < N → DiagonalInjective A ℓ L) →
    ∀ L → L < N → DiagonalInjective (power k A) (powerLevel k) L
  power-diag A zero tA N dA L L<N w off rows Fin.zero = by (0 NP.≟ L)
    where
    by : Dec (0 ≡.≡ L) → w Fin.zero ≈ 0#
    by (no ne) = off Fin.zero ne
    by (yes e) = trans (sym (trans (+-cong′ (*-identityˡ _) refl) (+-identityʳ _))) (rows Fin.zero e)
  power-diag A (suc k) tA N dA = ⊗-diag ℓ (powerLevel k) A (power k A) tA (power-triangular A k tA) N dA (power-diag A k tA N dA)

  -- Rows of total level < N of A^⊗k v vanish ⇒ v vanishes on columns of total level < N.
  power-injective-below : ∀ (A : Matrix m m) k → Triangular A ℓ → ∀ N → (∀ L → L < N → DiagonalInjective A ℓ L) →
    ∀ (v : Fin (m ^ k) → Carrier) → (∀ ρ → powerLevel k ρ < N → sum (λ κ → power k A ρ κ * v κ) ≈ 0#) →
    ∀ κ → powerLevel k κ < N → v κ ≈ 0#
  power-injective-below A k tA N dA = level-injective-below (power k A) (powerLevel k) N (power-triangular A k tA) (power-diag A k tA N dA)
