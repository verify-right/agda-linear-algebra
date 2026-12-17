{-# OPTIONS --safe --without-K #-}
-- Column coordinates for the relative presentation. No injectivity of B
-- is needed: the projected kernel already includes every relation on B.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.ColumnImage {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; _≈_; _+_; -_; trans; sym; refl; +-cong; +-assoc;
  +-identityʳ; -‿inverseʳ; -‿inverseˡ)
open import Matrix.Base semiring
open import LinearAlgebra.TensorPairing R using (transpose-mul)
open import Freyd.Kernel R using (WeakKernel)
open import Freyd.RelativeImage R using (Through; module Relative)
open import Data.Product.Base using (∃; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Level

Image : ∀ {m a p} → Matrix m a → Matrix m p → Set (c Level.⊔ ℓ)
Image {m} {a} {p} A Y = ∃ λ (X : Matrix a p) → A · X ≋ Y

turn : ∀ {m a p} (A : Matrix m a) (Y : Matrix m p) → Image A Y ⇔ Through (A ᵀ) (Y ᵀ)
turn A Y = mk⇔
  (λ (X , e) → X ᵀ , λ i j → trans (sym (transpose-mul A X i j)) (e j i))
  (λ (U , e) → U ᵀ , λ i j → trans (sym (transpose-mul U (A ᵀ) i j)) (e j i))

open import Freyd.Presentation semiring using (_⊞_; ·-distribˡ-⊞)
open import Freyd.RingBridge R using (negM)

Modulo : ∀ {m a p} → Matrix m a → Matrix m p → Matrix m p → Set (c Level.⊔ ℓ)
Modulo {a = a} {p} A Y Z = ∃ λ (U : Matrix a p) → Y ≋ ((A · U) ⊞ Z)

private
  diff : ∀ {m p} → Matrix m p → Matrix m p → Matrix m p
  diff Y Z = Y ⊞ negM Z

  restore : ∀ {m p} (Y Z : Matrix m p) → diff Y Z ⊞ Z ≋ Y
  restore Y Z i j = trans (+-assoc _ _ _)
    (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ _))

  cancel : ∀ {m p} {Y X Z : Matrix m p} → Y ⊞ Z ≋ X ⊞ Z → Y ≋ X
  cancel {Y = Y} {X} {Z} h i j = trans (sym (step (Y i j)))
    (trans (+-cong (h i j) refl) (step (X i j)))
    where
    step : ∀ a → (a + Z i j) + (- Z i j) ≈ a
    step a = trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseʳ _)) (+-identityʳ _))

difference : ∀ {m a p} (A : Matrix m a) (Y Z : Matrix m p) →
  Modulo A Y Z ⇔ Image A (diff Y Z)
difference A Y Z = mk⇔
  (λ (U , e) → U , cancel {Z = Z} (≋-trans (≋-sym e) (≋-sym (restore Y Z))))
  (λ (U , e) → U , λ i j → trans (sym (restore Y Z i j)) (+-cong (sym (e i j)) refl))

module Quotient (wk : WeakKernel) {m a b} (A : Matrix m a) (B : Matrix m b) where
  private module P = Relative wk (A ᵀ) (B ᵀ)
  open P public using (generators; presentation; inclusion)

  relations : Matrix b generators
  relations = P.preimage ᵀ

  lift : ∀ {p} (Y : Matrix b p) → Image A (B · Y) → Image relations Y
  lift Y h with Equivalence.to (turn A (B · Y)) h
  ... | U , eq = Equivalence.from (turn relations Y) (P.lift (Y ᵀ)
    (U , ≋-trans eq (transpose-mul B Y)))

  realize : ∀ {p} (Y : Matrix b p) → Image relations Y → Image A (B · Y)
  realize Y h with P.realize (Y ᵀ) (Equivalence.to (turn relations Y) h)
  ... | V , e = Equivalence.from (turn A (B · Y)) (V , ≋-trans e (≋-sym (transpose-mul B Y)))

  same-class : ∀ {p} (Y Z : Matrix b p) →
    Modulo relations Y Z ⇔ Modulo A (B · Y) (B · Z)
  same-class Y Z = mk⇔ forward backward
    where
    D = diff Y Z
    decompose : (B · D) ⊞ (B · Z) ≋ B · Y
    decompose = ≋-trans (≋-sym (·-distribˡ-⊞ B D Z))
      (·-cong {A = B} ≋-refl (restore Y Z))

    forward : Modulo relations Y Z → Modulo A (B · Y) (B · Z)
    forward h with realize D (Equivalence.to (difference relations Y Z) h)
    ... | U , e = U , λ i j → trans (sym (decompose i j)) (+-cong (sym (e i j)) refl)

    backward : Modulo A (B · Y) (B · Z) → Modulo relations Y Z
    backward (U , e) = Equivalence.from (difference relations Y Z)
      (lift D (U , cancel {Z = B · Z} (≋-trans (≋-sym e) (≋-sym decompose))))
