{-# OPTIONS --safe --without-K #-}
-- Footprint injectivity for Kronecker powers (any number k of variables).
-- Data: matrices Φ (jets of the basis), U (basis coordinates of monomials, U κ e = coefficient of basis element κ in
-- monomial e), J (jets of monomials) on Fin m, with J ≋ Φ·U, and a left inverse Ui·U ≋ I.
-- Levels: ℓ (jet order of a basis element) and δ (degree of a basis element / monomial), with s·ℓ ≤ δ.
-- Assume Φ level-triangular with injective diagonal blocks below N, and Uᵀ degree-triangular (a monomial of degree e
-- only involves basis elements of degree ≤ e).
-- Theorem (`power-footprint-injective`): if v : Fin (m ^ k) → R is supported on total degree < K ≤ s·N and the k-fold jets
-- Σ_e J^⊗k ρ e · v e vanish for all rows ρ of total jet order below N, then v = 0.
-- Proof: w = (U^⊗k) v has Φ^⊗k w = J^⊗k v (power-mul), so w vanishes below level N by `power-injective-below`, and above
-- by degree support; then v = (Ui^⊗k) w.
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.PowerFootprint {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroʳ; zeroˡ; *-identityˡ; +-identityʳ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ; ∑-comm; delta-left; *-distribˡ-sum; *-distribʳ-sum; ≋-sym; ≋-trans; ·-cong)
open import Matrix.Kronecker commutativeSemiring using (power; power-mul; power-transpose; power-cong; _⊗_; ⊗-cong; identity)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import LinearAlgebra.LevelTriangularPower R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡

power-I : ∀ {m} k → power k (I {m}) ≋ I {m ^ k}
power-I zero Fin.zero Fin.zero = refl
power-I {m} (suc k) = ≋-trans (⊗-cong {m} {m} {m ^ k} {m ^ k} {I} {I} (λ _ _ → refl) (power-I k)) (identity {m} {m ^ k})

-- w = U v.
mulVec : ∀ {n} → Matrix n n → (Fin n → Carrier) → Fin n → Carrier
mulVec {n} M v i = sum {n} (λ j → M i j * v j)

-- A (B v) = (A·B) v.
assoc-vec : ∀ {n} (A B : Matrix n n) (v : Fin n → Carrier) i → sum {n} (λ κ → A i κ * mulVec B v κ) ≈ mulVec (A · B) v i
assoc-vec {n} A B v i = trans (sum-cong-≋ {n} (λ κ → *-distribˡ-sum {n} (A i κ) (λ j → B κ j * v j)))
  (trans (∑-comm {n} {n} (λ κ j → A i κ * (B κ j * v j)))
    (sum-cong-≋ {n} (λ j → trans (sum-cong-≋ {n} (λ κ → sym (CommutativeRing.*-assoc R _ _ _)))
        (sym (*-distribʳ-sum {n} (v j) (λ κ → A i κ * B κ j))))))

sum-zeros : ∀ {n} (f : Fin n → Carrier) → (∀ q → f q ≈ 0#) → sum f ≈ 0#
sum-zeros {zero} f z = refl
sum-zeros {suc n} f z = trans (+-cong′ (z Fin.zero) (sum-zeros (λ q → f (Fin.suc q)) (λ q → z (Fin.suc q)))) (+-identityʳ 0#)

module _ {m : ℕ} (ℓ δ : Fin m → ℕ) (s : ℕ) (sℓδ : ∀ i → s ℕ.* ℓ i ≤ δ i) where

  power-scaled : ∀ k κ → s ℕ.* powerLevel ℓ k κ ≤ powerLevel δ k κ
  power-scaled zero κ = NP.≤-reflexive (NP.*-zeroʳ s)
  power-scaled (suc k) κ = NP.≤-trans (NP.≤-reflexive (NP.*-distribˡ-+ s _ _)) (NP.+-mono-≤ (sℓδ _) (power-scaled k _))

module _ {m : ℕ} (ℓ δ : Fin m → ℕ) (Φ U Ui J : Matrix m m) (s N K : ℕ)
         (tΦ : Triangular Φ ℓ) (dΦ : ∀ L → L < N → DiagonalInjective Φ ℓ L)
         (tU : Triangular (U ᵀ) δ) (JΦU : J ≋ Φ · U) (UiU : Ui · U ≋ I)
         (sℓδ : ∀ i → s ℕ.* ℓ i ≤ δ i) (K≤ : K ≤ s ℕ.* N) where

  power-footprint-injective : ∀ k (v : Fin (m ^ k) → Carrier) →
    (∀ e → K ≤ powerLevel δ k e → v e ≈ 0#) →
    (∀ ρ → powerLevel ℓ k ρ < N → mulVec (power k J) v ρ ≈ 0#) → ∀ e → v e ≈ 0#
  power-footprint-injective k v supp jz e = trans (sym (cancel e)) (sum-zeros _ (λ κ → trans (*-cong refl (w-zero κ)) (zeroʳ _)))
    where
    Uk = power k U
    w = mulVec Uk v
    JΦUk : power k J ≋ power k Φ · Uk
    JΦUk = ≋-trans (power-cong k JΦU) (power-mul k Φ U)
    rows : ∀ ρ → powerLevel ℓ k ρ < N → sum (λ κ → power k Φ ρ κ * w κ) ≈ 0#
    rows ρ lt = trans (assoc-vec (power k Φ) Uk v ρ) (trans (sum-cong-≋ {m ^ k} (λ j → *-cong (≋-sym JΦUk ρ j) refl)) (jz ρ lt))
    below : ∀ κ → powerLevel ℓ k κ < N → w κ ≈ 0#
    below = power-injective-below ℓ Φ k tΦ N dΦ w rows
    tUk : ∀ e κ → powerLevel δ k e < powerLevel δ k κ → Uk κ e ≈ 0#
    tUk e κ lt = trans (sym (power-transpose k U e κ)) (power-triangular δ (U ᵀ) k tU e κ lt)
    w-zero : ∀ κ → w κ ≈ 0#
    w-zero κ with powerLevel ℓ k κ NP.<? N
    ... | yes lt = below κ lt
    ... | no ¬lt = sum-zeros _ (λ j → term j)
      where
      K≤Δ : K ≤ powerLevel δ k κ
      K≤Δ = NP.≤-trans K≤ (NP.≤-trans (NP.*-monoʳ-≤ s (NP.≮⇒≥ ¬lt)) (power-scaled ℓ δ s sℓδ k κ))
      term : ∀ j → Uk κ j * v j ≈ 0#
      term j with K NP.≤? powerLevel δ k j
      ... | yes ge = trans (*-cong refl (supp j ge)) (zeroʳ _)
      ... | no ng = trans (*-cong (tUk j κ (NP.<-≤-trans (NP.≰⇒> ng) K≤Δ)) refl) (zeroˡ _)
    UikUk : power k Ui · Uk ≋ I
    UikUk = ≋-trans (≋-sym (power-mul k Ui U)) (≋-trans (power-cong k UiU) (power-I k))
    cancel : ∀ e → sum (λ κ → power k Ui e κ * w κ) ≈ v e
    cancel e = trans (assoc-vec (power k Ui) Uk v e) (trans (sum-cong-≋ {m ^ k} (λ j → *-cong (UikUk e j) refl)) (delta-left e v))
