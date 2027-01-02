{-# OPTIONS --safe --without-K #-}
-- The proposition N_(t·(e+1))(y) = ρ^t for all t, over any field. Clients over an extension field refer to
-- it by name, so that checking them does not compare two unfolded power structures.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Data.Product.Base using (Σ)
module LinearAlgebra.FiniteFieldNormResultantStatement {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ; suc; _*_)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField }) using (commutativeSemiring)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using () renaming (_^_ to _^ᴬ_)
open import LinearAlgebra.FiniteFieldNormCharacter isField inverse nontrivial using (norm)

NormRes : (q₀ e : ℕ) (y ρ : A) → Set
NormRes q₀ e y ρ = ∀ t → norm q₀ (t * suc e) y ≡ ρ ^ᴬ t
