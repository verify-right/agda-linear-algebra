{-# OPTIONS --safe --without-K #-}
-- Signed duality commutes with parallel composition (product of relations):
--   D(R₁ ∥ R₂) = D(R₁) ∥ D(R₂),   (R₁ ∥ R₂)(x₁‖x₂, y₁‖y₂) :⇔ R₁(x₁,y₁) ∧ R₂(x₂,y₂).
-- Only 0 ∈ R is used for (⇒): kernel-presented relations contain (0,0).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.SignedParallel {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using ()
open import Data.Fin.Base using (splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; _≐_)
open import Presentation.Join isField inverse nontrivial using (dot-++)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open import Data.Vec.Functional using (_++_)
open import Data.Vec.Functional.Properties using (lookup-++ˡ; lookup-++ʳ)
import Presentation.Image isField inverse nontrivial as Image
open CommutativeRing Field using (_*_; 0#; +-identityˡ; +-identityʳ) renaming (_+_ to _⊞_)

DualP : ∀ {a b} → (Row a → Row b → Set) → Row a → Row b → Set
DualP R u v = ∀ x y → R x y → dot x u ≡ dot y v

-- A relation is extensional if it respects pointwise equality, and linear-closed at 0 if (0,0) ∈ R.
Ext : ∀ {a b} → (Row a → Row b → Set) → Set
Ext R = ∀ {x x′ y y′} → x ≐ x′ → y ≐ y′ → R x y → R x′ y′

zr : ∀ {n} → Row n
zr _ = 0#

module _ {a₁ b₁ a₂ b₂ : ℕ} (R₁ : Row a₁ → Row b₁ → Set) (R₂ : Row a₂ → Row b₂ → Set) where

  Par : Row (a₁ ℕ.+ a₂) → Row (b₁ ℕ.+ b₂) → Set
  Par x y = R₁ (λ j → x (j ↑ˡ a₂)) (λ j → y (j ↑ˡ b₂)) × R₂ (λ j → x (a₁ ↑ʳ j)) (λ j → y (b₁ ↑ʳ j))

  vl : ∀ {a b} (p : Row a) (r : Row b) → (λ j → (p ++ r) (j ↑ˡ b)) ≐ p
  vl {a} {b} p r j = lookup-++ˡ p r j

  vr : ∀ {a b} (p : Row a) (r : Row b) → (λ j → (p ++ r) (a ↑ʳ j)) ≐ r
  vr {a} {b} p r j = lookup-++ʳ p r j

  -- (⇐)
  par-dual : ∀ u₁ v₁ u₂ v₂ → DualP R₁ u₁ v₁ → DualP R₂ u₂ v₂ → DualP Par (u₁ ++ u₂) (v₁ ++ v₂)
  par-dual u₁ v₁ u₂ v₂ d₁ d₂ x y (r₁ , r₂) =
    trans (dot-sym x (u₁ ++ u₂)) (trans (dot-++ u₁ u₂ x)
      (trans (cong₂ _⊞_ (trans (dot-sym u₁ _) (trans (d₁ _ _ r₁) (dot-sym _ v₁))) (trans (dot-sym u₂ _) (trans (d₂ _ _ r₂) (dot-sym _ v₂))))
        (trans (sym (dot-++ v₁ v₂ y)) (dot-sym (v₁ ++ v₂) y))))

  private
    lead : ∀ {m n} (x₁ : Row m) (u₁ : Row m) (u₂ : Row n) → dot (x₁ ++ (zr {n})) (u₁ ++ u₂) ≡ dot x₁ u₁
    lead {m} {n} x₁ u₁ u₂ = trans (dot-sym (x₁ ++ zr) (u₁ ++ u₂)) (trans (dot-++ u₁ u₂ (x₁ ++ zr))
      (trans (cong₂ _⊞_ (dot-cong u₁ (vl {m} {n} x₁ zr)) (trans (dot-cong u₂ (vr {m} {n} x₁ zr)) (Image.dot-zeroVec u₂)))
        (trans (+-identityʳ _) (dot-sym u₁ x₁))))

    trail : ∀ {m n} (x₂ : Row n) (u₁ : Row m) (u₂ : Row n) → dot ((zr {m}) ++ x₂) (u₁ ++ u₂) ≡ dot x₂ u₂
    trail {m} {n} x₂ u₁ u₂ = trans (dot-sym (zr ++ x₂) (u₁ ++ u₂)) (trans (dot-++ u₁ u₂ (zr ++ x₂))
      (trans (cong₂ _⊞_ (trans (dot-cong u₁ (vl {m} {n} zr x₂)) (Image.dot-zeroVec u₁)) (dot-cong u₂ (vr {m} {n} zr x₂)))
        (trans (+-identityˡ _) (dot-sym u₂ x₂))))

  -- (⇒), under the hypotheses that Rᵢ is extensional and contains (0,0).
  par-dual⇒₁ : Ext R₁ → Ext R₂ → R₂ zr zr → ∀ u₁ v₁ u₂ v₂ →
    DualP Par (u₁ ++ u₂) (v₁ ++ v₂) → DualP R₁ u₁ v₁
  par-dual⇒₁ e₁ e₂ z u₁ v₁ u₂ v₂ d x y r =
    trans (sym (lead x u₁ u₂)) (trans (d (x ++ zr) (y ++ zr)
      (e₁ (λ j → sym (vl {a₁} {a₂} x zr j)) (λ j → sym (vl {b₁} {b₂} y zr j)) r , e₂ (λ j → sym (vr {a₁} {a₂} x zr j)) (λ j → sym (vr {b₁} {b₂} y zr j)) z))
      (lead y v₁ v₂))

  par-dual⇒₂ : Ext R₁ → Ext R₂ → R₁ zr zr → ∀ u₁ v₁ u₂ v₂ →
    DualP Par (u₁ ++ u₂) (v₁ ++ v₂) → DualP R₂ u₂ v₂
  par-dual⇒₂ e₁ e₂ z u₁ v₁ u₂ v₂ d x y r =
    trans (sym (trail x u₁ u₂)) (trans (d (zr ++ x) (zr ++ y)
      (e₁ (λ j → sym (vl {a₁} {a₂} zr x j)) (λ j → sym (vl {b₁} {b₂} zr y j)) z , e₂ (λ j → sym (vr {a₁} {a₂} zr x j)) (λ j → sym (vr {b₁} {b₂} zr y j)) r))
      (trail y v₁ v₂))
