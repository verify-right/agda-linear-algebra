{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Freyd.RowIntersection {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; 0#; trans; refl; sym; +-cong)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ·-assoc; ·-cong)
open import Freyd.Cokernel semiring using (stack)
open import Freyd.RingBridge R using (negM)
open import Freyd.Kernel R
  using (WeakKernel; split-equation; colL; colR; hcat; hcat-product;
         colL-hcat; colR-hcat; neg-cancel)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)

module _ (WK : WeakKernel) where
  open WeakKernel WK

  module Pullback {a b n} (A : Matrix a n) (B : Matrix b n) where
    private
      stacked = stack A (negM B)
      K = proj₂ (ker stacked)

    generators = proj₁ (ker stacked)

    preimage : Matrix generators a
    preimage = colL K

    rightCoefficients : Matrix generators b
    rightCoefficients = colR {p = a} K

    intersection : Matrix generators n
    intersection = preimage · A

    agrees : intersection ≋ (rightCoefficients · B)
    agrees = split-equation K A B (ker-zero stacked)

    preimage-sound : ∀ {p} (L : Matrix p generators) →
      ((L · preimage) · A) ≋ ((L · rightCoefficients) · B)
    preimage-sound {p} L i j =
      trans (·-assoc L preimage A i j)
        (trans (·-cong {p} {generators} {n} {L} {L}
                  {intersection} {rightCoefficients · B} (λ _ _ → refl) agrees i j)
               (sym (·-assoc L rightCoefficients B i j)))

    intersection-left : ∀ {p} (L : Matrix p generators) →
      (L · intersection) ≋ ((L · preimage) · A)
    intersection-left L i j = sym (·-assoc L preimage A i j)

    intersection-right : ∀ {p} (L : Matrix p generators) →
      (L · intersection) ≋ ((L · rightCoefficients) · B)
    intersection-right L i j =
      trans (intersection-left L i j) (preimage-sound L i j)

    factor : ∀ {p} (U : Matrix p a) (V : Matrix p b) →
      (U · A) ≋ (V · B) →
      ∃ λ (L : Matrix p generators) →
        ((L · preimage) ≋ U) ×
        ((L · rightCoefficients) ≋ V)
    factor {p} U V equal = L , left , right
      where
      annihilates : (hcat U V · stacked) ≋ (λ _ _ → 0#)
      annihilates i j = trans (hcat-product U V A (negM B) i j)
        (trans (+-cong (equal i j) refl) (neg-cancel V B i j))

      witness = ker-fact stacked (hcat U V) annihilates
      L = proj₁ witness

      left : (L · preimage) ≋ U
      left i j = trans (proj₂ witness i (j ↑ˡ b)) (colL-hcat U V i j)

      right : (L · rightCoefficients) ≋ V
      right i j = trans (proj₂ witness i (a ↑ʳ j)) (colR-hcat U V i j)

    intersection-factors : ∀ {p} (U : Matrix p a) (V : Matrix p b) →
      (U · A) ≋ (V · B) →
      ∃ λ (L : Matrix p generators) → (L · intersection) ≋ (U · A)
    intersection-factors {p} U V equal with factor U V equal
    ... | L , left , _ = L , λ i j →
      trans (sym (·-assoc L preimage A i j))
        (·-cong {p} {a} {n} {L · preimage} {U} {A} {A} left (λ _ _ → refl) i j)
