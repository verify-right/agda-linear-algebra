{-# OPTIONS --safe --without-K #-}

-- Tensors of all shapes and restrictions between them as one category.
--
-- `act` makes tensors a presheaf on families of matrices (`presheaf`). Its
-- category of elements has the tensors as objects, and an arrow T → S is a
-- family As with act As S ≈ T, that is, a restriction S ≥ T (`restrictions`).
-- `restricts-map`: an operation on tensors that commutes with `act`, up to a
-- change G of the matrices, preserves restriction. Permuting legs, adding legs
-- and taking copies are such operations.
-- Reference: E. Riehl, Category Theory in Context, 2016, section 2.4,
-- https://math.jhu.edu/~eriehl/context.pdf
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.RestrictionCategory {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (refl; sym; trans)
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Structures using (IsEquivalence)
import Matrix.Category as Matrix
open import Shape.Category using (IsCategory; IsPresheaf)
open import Shape.Elements using (Element; elements; element-map)
open import Tensor.Finite R
open import Tensor.Restriction R

presheaf : IsPresheaf {Hom = Maps} {X = Tensor} _≋ᵐ_ (λ {ds} → idMaps ds) _⊙_ _≈ᵗ_ act
presheaf = record
  { isEquivalence = record { refl = λ _ → refl ; sym = λ e i → sym (e i) ; trans = λ e e′ i → trans (e i) (e′ i) }
  ; act-cong = act-cong
  ; act-id   = act-id _
  ; act-⨾    = act-comp
  }

-- Families of matrices form a category, leg by leg.
families : IsCategory {Hom = Maps} _≋ᵐ_ (λ {ds} → idMaps ds) _⊙_
families = record
  { isEquivalence = record { refl = ≋ᵐ-refl ; sym = sym′ ; trans = trans′ }
  ; ⨾-cong = cong′ ; ⨾-identityˡ = identityˡ ; ⨾-identityʳ = identityʳ ; ⨾-assoc = assoc }
  where
  module M = IsCategory (Matrix.category R)
  module E {a b} = IsEquivalence (M.isEquivalence {a} {b})
  sym′ : ∀ {es ds} {As Bs : Maps es ds} → As ≋ᵐ Bs → Bs ≋ᵐ As
  sym′ []       = []
  sym′ (e ∷ es) = E.sym e ∷ sym′ es
  trans′ : ∀ {es ds} {As Bs Cs : Maps es ds} → As ≋ᵐ Bs → Bs ≋ᵐ Cs → As ≋ᵐ Cs
  trans′ []       []         = []
  trans′ (e ∷ es) (e′ ∷ es′) = E.trans e e′ ∷ trans′ es es′
  cong′ : ∀ {es fs ds} {As As′ : Maps es fs} {Bs Bs′ : Maps fs ds} → As ≋ᵐ As′ → Bs ≋ᵐ Bs′ → (As ⊙ Bs) ≋ᵐ (As′ ⊙ Bs′)
  cong′ []       []         = []
  cong′ (e ∷ es) (e′ ∷ es′) = M.⨾-cong e e′ ∷ cong′ es es′
  identityˡ : ∀ {es ds} (As : Maps es ds) → (idMaps es ⊙ As) ≋ᵐ As
  identityˡ []       = []
  identityˡ (A ∷ As) = M.⨾-identityˡ A ∷ identityˡ As
  identityʳ : ∀ {es ds} (As : Maps es ds) → (As ⊙ idMaps ds) ≋ᵐ As
  identityʳ []       = []
  identityʳ (A ∷ As) = M.⨾-identityʳ A ∷ identityʳ As
  assoc : ∀ {es fs gs ds} (As : Maps es fs) (Bs : Maps fs gs) (Cs : Maps gs ds) → ((As ⊙ Bs) ⊙ Cs) ≋ᵐ (As ⊙ (Bs ⊙ Cs))
  assoc []       []       []       = []
  assoc (A ∷ As) (B ∷ Bs) (C ∷ Cs) = M.⨾-assoc A B C ∷ assoc As Bs Cs

Arrow : ∀ {es ds} → Tensor es → Tensor ds → Set _
Arrow = Element {Hom = Maps} {Tensor} _≈ᵗ_ act (λ _ → ⊤)

toArrow : ∀ {ds es} {S : Tensor ds} {T : Tensor es} → Restricts S T → Arrow T S
toArrow (restricts As e) = As , tt , e

fromArrow : ∀ {ds es} {S : Tensor ds} {T : Tensor es} → Arrow T S → Restricts S T
fromArrow (As , _ , e) = restricts As e

restrictions : IsCategory {Obj = Σ Shape Tensor} {Hom = λ (_ , T) (_ , S) → Arrow T S} (λ f g → proj₁ f ≋ᵐ proj₁ g) _ _
restrictions = elements presheaf ≋ᵐ-refl (λ _ → ⊤) tt (λ _ _ → tt) families

restricts-map : ∀ {ds es ds′ es′} (G : Maps es ds → Maps es′ ds′) (τ : Tensor ds → Tensor ds′) (τ′ : Tensor es → Tensor es′) →
  (∀ {U V} → U ≈ᵗ V → τ′ U ≈ᵗ τ′ V) → (∀ As S → act (G As) (τ S) ≈ᵗ τ′ (act As S)) →
  ∀ {S T} → Restricts S T → Restricts (τ S) (τ′ T)
restricts-map G τ τ′ τ′-cong natural r =
  fromArrow (element-map {Hom = Maps} {X = Tensor} {_~_ = _≈ᵗ_} {act = act} {P = λ _ → ⊤}
    {Hom′ = Maps} {Y = Tensor} {_~′_ = _≈ᵗ_} {act′ = act} {Q = λ _ → ⊤} (λ e e′ i → trans (e i) (e′ i)) G (λ p → p) τ′ τ τ′-cong natural (toArrow r))
