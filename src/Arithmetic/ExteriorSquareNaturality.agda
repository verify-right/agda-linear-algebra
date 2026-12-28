{-# OPTIONS --safe --without-K #-}
-- Naturality of ∧²: a ring homomorphism φ : R → R′ (preserving +, ·, and negation) commutes with 2×2 minors,
--     φ (mn B i k j l) = mn (φ ∘ B) i k j l,
-- that is, ∧²(φ B) = φ(∧² B) entrywise (`minor-natural`).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)
module Arithmetic.ExteriorSquareNaturality
  {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A} (R : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  {A′ : Set} {_⊕′_ _⊗′_ : A′ → A′ → A′} {⊖′_ : A′ → A′} {𝟘′ 𝟙′ : A′} (R′ : IsCommutativeRing _≡_ _⊕′_ _⊗′_ ⊖′_ 𝟘′ 𝟙′)
  (φ : A → A′)
  (φ-+ : ∀ x y → φ (x ⊕ y) ≡ φ x ⊕′ φ y) (φ-* : ∀ x y → φ (x ⊗ y) ≡ φ x ⊗′ φ y) (φ-neg : ∀ x → φ (⊖ x) ≡ ⊖′ φ x)
  where

open import Data.Fin.Base using (Fin)
import Arithmetic.ExteriorSquare R as E
import Arithmetic.ExteriorSquare R′ as E′

minor-natural : ∀ {m} (B : Fin m → Fin m → A) i k j l →
  φ (E.mn B i k j l) ≡ E′.mn (λ a b → φ (B a b)) i k j l
minor-natural B i k j l = trans (φ-+ _ _) (cong₂ _⊕′_ (trans (φ-* _ _) refl) (trans (φ-neg _) (cong ⊖′_ (φ-* _ _))))
