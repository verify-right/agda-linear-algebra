{-# OPTIONS --safe --without-K #-}
-- Data for a finite field extension with explicit base coordinates.
-- A client supplies the field operations, embedding and inverse coordinate
-- maps. The dimension equation records the intended cardinality of K.
module LinearAlgebra.EffectiveFiniteExtension where

open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (does)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

record Extension (q d Q : ℕ) : Set₁ where
  infixl 6 _+F_ _+K_
  infixl 7 _*F_ _*K_
  infix 8 -F_ -K_
  field
    card-K : Q ≡ q ^ d

    _+F_ _*F_ : Fin q → Fin q → Fin q
    -F_ : Fin q → Fin q
    zeroF oneF : Fin q
    field-F : IsCommutativeRing _≡_ _+F_ _*F_ -F_ zeroF oneF
    inverse-F : ∀ x → x ≢ zeroF → ∃ λ y → x *F y ≡ oneF
    nontrivial-F : oneF ≢ zeroF

    _+K_ _*K_ : Fin Q → Fin Q → Fin Q
    -K_ : Fin Q → Fin Q
    zeroK oneK : Fin Q
    field-K : IsCommutativeRing _≡_ _+K_ _*K_ -K_ zeroK oneK
    inverse-K : ∀ x → x ≢ zeroK → ∃ λ y → x *K y ≡ oneK
    nontrivial-K : oneK ≢ zeroK

    embed : Fin q → Fin Q
    embed-injective : ∀ {x y} → embed x ≡ embed y → x ≡ y
    embed-zero : embed zeroF ≡ zeroK
    embed-one : embed oneF ≡ oneK
    embed-add : ∀ x y → embed (x +F y) ≡ embed x +K embed y
    embed-mul : ∀ x y → embed (x *F y) ≡ embed x *K embed y

    basis : Fin d → Fin Q
    coordinates : Fin Q → Fin d → Fin q
    expand : (Fin d → Fin q) → Fin Q
    expand-coordinates : ∀ x → expand (coordinates x) ≡ x
    coordinates-expand : ∀ v i → coordinates (expand v) i ≡ v i
    -- Without function extensionality, pointwise equal coordinate
    -- functions need not give equal values of expand; this field says
    -- that coordinates determine the element.
    coordinates-injective : ∀ {x y} → (∀ i → coordinates x i ≡ coordinates y i) → x ≡ y
    expand-add : ∀ u v → expand (λ i → u i +F v i) ≡ expand u +K expand v
    expand-scale : ∀ a v → expand (λ i → a *F v i) ≡ embed a *K expand v
    basis-coordinate : ∀ i j → coordinates (basis i) j ≡
      (if does (i ≟ j) then oneF else zeroF)
