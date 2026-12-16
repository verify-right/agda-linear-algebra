{-# OPTIONS --safe --without-K #-}
-- Tensor products of factorised Hankel-type pairings.
-- A *pairing factorisation* of H : B × B through J : q × B and M : q × q is H ≋ Jᵀ · (M · J).
-- In multiplicity codes: J = jets of monomials, M = block-diagonal Leibniz/Hermite weights, H e e' = Λ(X^{e+e'}).
-- Results:
--   * `⊗-factor`, `power-factor`: factorisations tensor and take Kronecker powers (mixed product, transposes).
--   * `Vanishing H δ T`: H e e' = 0 whenever δ e + δ e' < T.  `⊗-vanishing`, `power-vanishing`: thresholds add.
--   * `bil-factor`: vᵀ H u = (J v)ᵀ M (J u).
--   * `bil-vanishing`: if v is supported on δ < k and u on δ ≤ T − k then vᵀ H u = 0.
-- Together: the k-variable orthogonality of jets of f (degree < k) and M-transformed jets of g (degree ≤ N − k).
open import Algebra.Bundles using (CommutativeRing)
import Level
module LinearAlgebra.TensorPairing {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroʳ; zeroˡ; *-comm; +-identityʳ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; _ᵀ; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; ≋-sym; ≋-trans; ≋-refl; ·-cong; ·-assoc)
open import Matrix.Kronecker commutativeSemiring using (power; power-cong; _⊗_; ⊗-cong; transpose; mixed-product)
open import LinearAlgebra.LevelTriangularPower R using (⊗level; powerLevel)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; remQuot)
import Data.Fin.Base as Fin
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡

Factor : ∀ {q B} → Matrix q B → Matrix q q → Matrix B B → Set ℓr
Factor J M H = H ≋ J ᵀ · (M · J)

⊗-factor : ∀ {q₁ B₁ q₂ B₂} {J₁ : Matrix q₁ B₁} {M₁ H₁} {J₂ : Matrix q₂ B₂} {M₂ H₂} →
  Factor J₁ M₁ H₁ → Factor J₂ M₂ H₂ → Factor (J₁ ⊗ J₂) (M₁ ⊗ M₂) (H₁ ⊗ H₂)
⊗-factor {q₁} {B₁} {q₂} {B₂} {J₁} {M₁} {H₁} {J₂} {M₂} {H₂} f₁ f₂ =
  ≋-trans (⊗-cong f₁ f₂)
    (≋-trans (≋-sym (mixed-product (J₁ ᵀ) (J₂ ᵀ) (M₁ · J₁) (M₂ · J₂)))
      (·-cong (≋-sym (transpose J₁ J₂)) (≋-sym (mixed-product M₁ M₂ J₁ J₂))))

power-factor : ∀ {q B} {J : Matrix q B} {M H} n → Factor J M H → Factor (power n J) (power n M) (power n H)
power-factor zero f Fin.zero Fin.zero = sym (trans (+-identityʳ _) (trans (*-cong refl (trans (+-identityʳ _) (CommutativeRing.*-identityˡ R _))) (CommutativeRing.*-identityˡ R _)))
power-factor {q} {B} {J} {M} {H} (suc k) f = ⊗-factor {q} {B} {q ^ k} {B ^ k} {J} {M} {H} {power k J} {power k M} {power k H} f (power-factor k f)

------------------------------------------------------------------------
-- Vanishing below a threshold

Vanishing : ∀ {B} → Matrix B B → (Fin B → ℕ) → ℕ → Set ℓr
Vanishing H δ T = ∀ e e′ → δ e ℕ.+ δ e′ < T → H e e′ ≈ 0#

private
  swap-middle : ∀ a b c d → (a ℕ.+ b) ℕ.+ (c ℕ.+ d) ≡.≡ (a ℕ.+ c) ℕ.+ (b ℕ.+ d)
  swap-middle a b c d = ≡.trans (NP.+-assoc a b (c ℕ.+ d)) (≡.trans (≡.cong (a ℕ.+_) (≡.sym (NP.+-assoc b c d)))
    (≡.trans (≡.cong (λ z → a ℕ.+ (z ℕ.+ d)) (NP.+-comm b c)) (≡.trans (≡.cong (a ℕ.+_) (NP.+-assoc c b d)) (≡.sym (NP.+-assoc a c (b ℕ.+ d))))))

⊗-vanishing : ∀ {B₁ B₂} {H₁ : Matrix B₁ B₁} {H₂ : Matrix B₂ B₂} {δ₁ δ₂ T₁ T₂} →
  Vanishing H₁ δ₁ T₁ → Vanishing H₂ δ₂ T₂ → Vanishing (H₁ ⊗ H₂) (⊗level δ₁ δ₂) (T₁ ℕ.+ T₂)
⊗-vanishing {B₁} {B₂} {H₁} {H₂} {δ₁} {δ₂} {T₁} {T₂} v₁ v₂ x y lt = by (δ₁ i ℕ.+ δ₁ j NP.<? T₁)
  where
  i = proj₁ (remQuot {B₁} B₂ x)
  k = proj₂ (remQuot {B₁} B₂ x)
  j = proj₁ (remQuot {B₁} B₂ y)
  l = proj₂ (remQuot {B₁} B₂ y)
  by : Dec (δ₁ i ℕ.+ δ₁ j < T₁) → H₁ i j * H₂ k l ≈ 0#
  by (yes a) = trans (*-cong (v₁ i j a) refl) (zeroˡ _)
  by (no ¬a) = trans (*-cong refl (v₂ k l (NP.+-cancelˡ-< T₁ _ _
      (NP.≤-<-trans (NP.+-monoˡ-≤ _ (NP.≮⇒≥ ¬a)) (≡.subst (_< T₁ ℕ.+ T₂) (swap-middle (δ₁ i) (δ₂ k) (δ₁ j) (δ₂ l)) lt))))) (zeroʳ _)

power-vanishing : ∀ {B} {H : Matrix B B} {δ T} → Vanishing H δ T → ∀ n → Vanishing (power n H) (powerLevel δ n) (n ℕ.* T)
power-vanishing v zero e e′ ()
power-vanishing {B} {H} {δ} {T} v (suc n) = ⊗-vanishing {B} {B ^ n} {H} {power n H} {δ} {powerLevel δ n} {T} {n ℕ.* T} v (power-vanishing v n)

------------------------------------------------------------------------
-- The bilinear form  Vᵀ A U  on column matrices.

form : ∀ {m n} → Matrix m n → Matrix m 1 → Matrix n 1 → Carrier
form A V U = (((V ᵀ) · A) · U) Fin.zero Fin.zero

transpose-mul : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (A · B) ᵀ ≋ B ᵀ · A ᵀ
transpose-mul {k = k} A B i j = sum-cong-≋ {k} (λ l → *-comm _ _)

-- Vᵀ (Jᵀ M J) U = (J V)ᵀ M (J U).
form-factor : ∀ {q B} (J : Matrix q B) (M : Matrix q q) (H : Matrix B B) → Factor J M H → ∀ V U → form H V U ≈ form M (J · V) (J · U)
form-factor {q} {B} J M H f V U =
  ≋-trans {m = 1} {n = 1} (·-cong {1} {B} {1} {(V ᵀ) · H} {(V ᵀ) · (J ᵀ · (M · J))} {U} {U} (·-cong {1} {B} {B} {V ᵀ} {V ᵀ} {H} {J ᵀ · (M · J)} ≋-refl f) ≋-refl)
  (≋-trans {m = 1} {n = 1} (·-cong {1} {B} {1} {(V ᵀ) · (J ᵀ · (M · J))} {((V ᵀ) · J ᵀ) · (M · J)} {U} {U} (≋-sym (·-assoc (V ᵀ) (J ᵀ) (M · J))) ≋-refl)
    (≋-trans {m = 1} {n = 1} (·-cong {1} {B} {1} {((V ᵀ) · J ᵀ) · (M · J)} {(((V ᵀ) · J ᵀ) · M) · J} {U} {U} (≋-sym (·-assoc ((V ᵀ) · J ᵀ) M J)) ≋-refl)
      (≋-trans {m = 1} {n = 1} (·-assoc (((V ᵀ) · J ᵀ) · M) J U)
        (·-cong {1} {q} {1} {((V ᵀ) · J ᵀ) · M} {((J · V) ᵀ) · M} {J · U} {J · U} (·-cong {1} {q} {q} {(V ᵀ) · J ᵀ} {(J · V) ᵀ} {M} {M} (≋-sym (transpose-mul J V)) ≋-refl) ≋-refl)))) Fin.zero Fin.zero

-- Supports: V vanishes at degree ≥ k, U vanishes at degree > T − k.
form-vanishing : ∀ {B} (H : Matrix B B) δ T k → k ≤ T → Vanishing H δ T → ∀ (V U : Matrix B 1) →
  (∀ e → k ≤ δ e → V e Fin.zero ≈ 0#) → (∀ e → T ∸ k < δ e → U e Fin.zero ≈ 0#) → form H V U ≈ 0#
form-vanishing {B} H δ T k k≤T van V U vs us = sum-zeros′ _ (λ e′ → by e′ (T ∸ k NP.<? δ e′))
  where
  sum-zeros′ : ∀ {n} (f : Fin n → Carrier) → (∀ q → f q ≈ 0#) → sum f ≈ 0#
  sum-zeros′ {zero} f z = refl
  sum-zeros′ {suc n} f z = trans (+-cong′ (z Fin.zero) (sum-zeros′ (λ q → f (Fin.suc q)) (λ q → z (Fin.suc q)))) (+-identityʳ 0#)
  by : ∀ e′ → Dec (T ∸ k < δ e′) → (sum {B} (λ e → (V ᵀ) Fin.zero e * H e e′) * U e′ Fin.zero) ≈ 0#
  by e′ (yes gt) = trans (*-cong refl (us e′ gt)) (zeroʳ _)
  by e′ (no ngt) = trans (*-cong (sum-zeros′ _ (λ e → term e (k NP.≤? δ e))) refl) (zeroˡ _)
    where
    arith : ∀ a b → a < k → b ≤ T ∸ k → a ℕ.+ b < T
    arith a b a<k b≤ = NP.≤-trans (NP.+-mono-≤ a<k b≤) (NP.≤-reflexive (NP.m+[n∸m]≡n k≤T))
    term : ∀ e → Dec (k ≤ δ e) → V e Fin.zero * H e e′ ≈ 0#
    term e (yes ge) = trans (*-cong (vs e ge) refl) (zeroˡ _)
    term e (no ng) = trans (*-cong refl (van e e′ (arith (δ e) (δ e′) (NP.≰⇒> ng) (NP.≮⇒≥ ngt)))) (zeroʳ _)
