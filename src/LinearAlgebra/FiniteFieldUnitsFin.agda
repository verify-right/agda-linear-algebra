{-# OPTIONS --safe --without-K #-}
-- The unit list of a finite field with carrier `Fin n`: the nonzero elements `filter (≢ 𝟘) (allFin n)`.
-- It has n − 1 elements; for odd n = 2h + 1 it has h + h elements.
-- The counting step removes one element z of a duplicate-free list: |xs| = 1 + |filter (≢ z) xs|.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module LinearAlgebra.FiniteFieldUnitsFin {n : ℕ}
  {_⊕_ _⊗_ : Fin n → Fin n → Fin n} {⊖_ : Fin n → Fin n} {𝟘 𝟙 : Fin n}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ (Fin n) λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (¬?)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; _∷_; []; filter; length; allFin)
open import Data.List.Properties using (filter-all; filter-accept; filter-reject)
open import Data.List.Relation.Unary.All using (All; tabulate) renaming (_∷_ to _∷ᴬ_; [] to []ᴬ)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MemberP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial using (UnitList)

private
  module R = CommutativeRing (record { isCommutativeRing = isField })

-- The nonzero elements, in index order.
units : List (Fin n)
units = filter (λ x → ¬? (x ≟ 𝟘)) (allFin n)

-- Removing an element z of a duplicate-free list shortens it by one.
length-remove : ∀ (xs : List (Fin n)) z → Unique xs → z ∈ xs →
  suc (length (filter (λ x → ¬? (x ≟ z)) xs)) ≡ length xs
length-remove (x ∷ xs) z (x∉ ∷ _) (here z≡x) with x ≟ z
... | yes _ = cong suc (cong length (filter-all (λ x → ¬? (x ≟ z)) (subst (λ v → All (_≢ v) xs) (sym z≡x) (flip≢ x∉))))
  where
  flip≢ : ∀ {ws} → All (x ≢_) ws → All (_≢ x) ws
  flip≢ []ᴬ = []ᴬ
  flip≢ (p ∷ᴬ ps) = (λ e → p (sym e)) ∷ᴬ flip≢ ps
... | no x≢z = ⊥-elim (x≢z (sym z≡x))
length-remove (x ∷ xs) z (x∉ ∷ uxs) (there z∈) with x ≟ z
... | yes x≡z = ⊥-elim (lookup x∉ z∈ x≡z)
  where
  lookup : ∀ {ws} → All (x ≢_) ws → z ∈ ws → x ≢ z
  lookup (p ∷ᴬ _) (here refl) = p
  lookup (_ ∷ᴬ ps) (there w) = lookup ps w
... | no _ = cong suc (length-remove xs z uxs z∈)

unitList : UnitList units
unitList = record
  { nonzero = tabulate (λ {x} x∈ → proj₂ (MemberP.∈-filter⁻ (λ v → ¬? (v ≟ 𝟘)) {x} {allFin n} x∈))
  ; unique = UniqueP.filter⁺ (λ x → ¬? (x ≟ 𝟘)) (allFin⁺ n)
  ; complete = λ x≢0 → MemberP.∈-filter⁺ (λ x → ¬? (x ≟ 𝟘)) (MemberP.∈-allFin _) x≢0
  }

length-units : suc (length units) ≡ n
length-units = trans (length-remove (allFin n) 𝟘 (allFin⁺ n) (MemberP.∈-allFin 𝟘)) (lengthAllFin n)

  where
  import Data.List.Properties
  lengthAllFin : ∀ m → length (allFin m) ≡ m
  lengthAllFin m = Data.List.Properties.length-tabulate (λ i → i)

-- n = 2h + 1 gives 2h nonzero elements.
length-units-odd : ∀ {h} → n ≡ suc (h + h) → length units ≡ h + h
length-units-odd {h} odd = Data.Nat.Properties.suc-injective (trans length-units odd)
  where import Data.Nat.Properties

-- 𝟙 ⊕ 𝟙 ≢ 𝟘 (characteristic ≠ 2) gives ⊖𝟙 ≢ 𝟙.
neg1≢1 : 𝟙 ⊕ 𝟙 ≢ 𝟘 → ⊖ 𝟙 ≢ 𝟙
neg1≢1 two ne = two (trans (cong (𝟙 ⊕_) (sym ne)) (R.-‿inverseʳ 𝟙))
