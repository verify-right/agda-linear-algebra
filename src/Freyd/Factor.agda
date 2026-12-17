{-# OPTIONS --safe --without-K #-}
-- CoqEAL fpmod.v factorP, with monicity expressed on arbitrary rows.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.Factor {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; trans; sym; refl; +-cong; +-assoc; +-comm; +-identityʳ)
open import Matrix.Base semiring
open import Freyd.Presentation semiring using (Obj; Map; map; _∘_; _≈P_; _⊞_; ·-distribˡ-⊞; ·-distribʳ-⊞)
open Obj
open Map
open import Freyd.Kernel R using (split-product; hcat-product; hcat; colL; colR; neg-cancelˡ)
open import Freyd.Cokernel semiring using (stack)
open import Freyd.RelativeImage R using (Through)
open import Freyd.RingBridge R using (negM; one; ≈P⇒≈¹; ≈¹⇒≈P)
open import Data.Product.Base using (∃; _,_)
open import Function.Bundles using (_⇔_; mk⇔)
import Level

Reflects : ∀ {Y Z} → Map Y Z → Set (c Level.⊔ ℓ)
Reflects {Y} {Z} f = ∀ {p} (U : Matrix p (gen Y)) →
  Through (ρ Z) (U · datum f) → Through (ρ Y) U

module _ {X Y Z : Obj} (f : Map Y Z) (g : Map X Z) where
  Factors = ∃ λ (t : Map X Y) → g ≈P (f ∘ t)
  Vanishes = Through (stack (ρ Z) (datum f)) (datum g)

  project : Factors → Vanishes
  project (t , h) with ≈P⇒≈¹ h
  ... | one L e = hcat L (datum t) , λ i j →
    trans (hcat-product L (datum t) (ρ Z) (datum f) i j) (trans (+-comm _ _) (sym (e i j)))

  factor : Reflects f → Vanishes → Factors
  factor mono (M , eq) = finish (mono (ρ X · H) (W ⊞ negM K , residual))
    where
    L = colL {p = rel Z} M
    H = colR {p = rel Z} M
    A = ρ Z
    B = datum f
    K = ρ X · L
    W = witness g
    e : datum g ≋ ((H · B) ⊞ (L · A))
    e i j = trans (sym (eq i j)) (trans (split-product M A B i j) (+-comm _ _))

    expanded : W · A ≋ (((ρ X · H) · B) ⊞ (K · A))
    expanded i j = trans (sym (respects g i j))
      (trans (·-cong {A = ρ X} ≋-refl e i j)
        (trans (·-distribˡ-⊞ (ρ X) (H · B) (L · A) i j)
          (+-cong (sym (·-assoc (ρ X) H B i j)) (sym (·-assoc (ρ X) L A i j)))))

    residual : (W ⊞ negM K) · A ≋ (ρ X · H) · B
    residual i j = trans (·-distribʳ-⊞ W (negM K) A i j)
      (trans (+-cong (expanded i j) refl) (trans (+-assoc _ _ _)
        (trans (+-cong refl (neg-cancelˡ K A i j)) (+-identityʳ _))))

    finish : Through (ρ Y) (ρ X · H) → Factors
    finish (V , v) = map H V (≋-sym v) , ≈¹⇒≈P (one L e)

  criterion : Reflects f → Vanishes ⇔ Factors
  criterion mono = mk⇔ (factor mono) project
