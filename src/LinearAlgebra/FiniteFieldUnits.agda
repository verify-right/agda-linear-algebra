{-# OPTIONS --safe --without-K #-}
-- The unit group of a finite field: Fermat's little theorem for the list of nonzero elements.
--
-- A unit list of a field K is a list U that contains every nonzero element of K exactly once
-- and nothing else (`UnitList`). For a nonzero a, multiplication by a permutes U, so
-- a^|U| = 1 (`fermat`). This is the finite-field instance of
-- `Prime.Domain.fermat-from-permutation` (agda-number-theory).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., Cambridge University Press,
--   1997, Chapter 2 (a^(q−1) = 1 for a ≠ 0 in F_q). Theorem number not checked.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (Σ)

module LinearAlgebra.FiniteFieldUnits {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; setoid)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (Σ)
open import Relation.Nullary using (yes; no)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MemberP
import Data.List.Relation.Binary.Permutation.Propositional as Perm

-- Every nonzero element occurs exactly once; no zero.
record UnitList (U : List A) : Set where
  field
    nonzero : All (λ x → x ≢ 𝟘) U
    unique : Unique U
    complete : ∀ {x} → x ≢ 𝟘 → x ∈ U

open import LinearAlgebra.FieldIntegral isField inverse using (integral)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-assoc; *-comm; *-identityˡ; zeroʳ; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
import Finite.UniquePermutation (setoid A) as UP

domain : ∀ a b → a ⊗ b ≡ 𝟘 → a ≡ 𝟘 ⊎ b ≡ 𝟘
domain a b ab with a ≟ 𝟘
... | yes a≡0 = inj₁ a≡0
... | no a≢0 with b ≟ 𝟘
...   | yes b≡0 = inj₂ b≡0
...   | no b≢0 = ⊥-elim (integral a≢0 b≢0 ab)

import Prime.Domain (record { isCommutativeRing = isField }) domain nontrivial as PD

-- Cancellation of a nonzero factor.
cancel-left : ∀ {a x y} → a ≢ 𝟘 → a ⊗ x ≡ a ⊗ y → x ≡ y
cancel-left {a} {x} {y} a≢0 eq = trans (sym (*-identityˡ x)) (trans (cong (_⊗ x) (sym ba≡1))
    (trans (*-assoc b a x) (trans (cong (b ⊗_) eq) (trans (sym (*-assoc b a y))
    (trans (cong (_⊗ y) ba≡1) (*-identityˡ y))))))
  where
  b = proj₁ (inverse a a≢0)
  ba≡1 : b ⊗ a ≡ 𝟙
  ba≡1 = trans (*-comm b a) (proj₂ (inverse a a≢0))

nz : ∀ {U x} → All (λ y → y ≢ 𝟘) U → x ∈ U → x ≢ 𝟘
nz (px ∷ _) (here refl) = px
nz (_ ∷ pxs) (there x∈) = nz pxs x∈

-- Multiplication by a nonzero a permutes the unit list.
scale-unique : ∀ {U} → UnitList U → ∀ {a} → a ≢ 𝟘 → Unique (map (a ⊗_) U)
scale-unique units a≢0 = UniqueP.map⁺ (cancel-left a≢0) (UnitList.unique units)

scale-forward : ∀ {U} → UnitList U → ∀ {a} → a ≢ 𝟘 → ∀ {z} → z ∈ map (a ⊗_) U → z ∈ U
scale-forward {U} units {a} a≢0 {z} z∈ with MemberP.∈-map⁻ (a ⊗_) z∈
... | x , x∈U , refl = UnitList.complete units (integral a≢0 (nz (UnitList.nonzero units) x∈U))

scale-backward : ∀ {U} → UnitList U → ∀ {a} → a ≢ 𝟘 → ∀ {z} → z ∈ U → z ∈ map (a ⊗_) U
scale-backward {U} units {a} a≢0 {z} z∈U =
  subst (_∈ map (a ⊗_) U) (trans (sym (*-assoc a b z)) (trans (cong (_⊗ z) hab) (*-identityˡ z)))
        (MemberP.∈-map⁺ (a ⊗_) b⋅z∈U)
  where
  b = proj₁ (inverse a a≢0)
  hab : a ⊗ b ≡ 𝟙
  hab = proj₂ (inverse a a≢0)
  b≢0 : b ≢ 𝟘
  b≢0 b≡0 = nontrivial (trans (sym hab) (trans (cong (a ⊗_) b≡0) (zeroʳ a)))
  b⋅z∈U : b ⊗ z ∈ U
  b⋅z∈U = UnitList.complete units (integral b≢0 (nz (UnitList.nonzero units) z∈U))

-- Fermat: a^|U| = 1 for every nonzero a.
fermat : ∀ {U} → UnitList U → ∀ {a} → a ≢ 𝟘 → a ^ length U ≡ 𝟙
fermat {U} units {a} a≢0 = PD.fermat-from-permutation a U (UnitList.nonzero units)
  (UP.unique-same-members-permutation (map (a ⊗_) U) U (scale-unique units a≢0) (UnitList.unique units)
    (scale-forward units a≢0) (scale-backward units a≢0))
