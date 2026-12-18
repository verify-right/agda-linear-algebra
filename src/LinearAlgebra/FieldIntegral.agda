{-# OPTIONS --safe --without-K #-}
-- A commutative ring in which every nonzero element has an inverse has no
-- zero divisors.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; cong)
module LinearAlgebra.FieldIntegral {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open ≡-Reasoning
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-assoc; *-identityʳ; zeroˡ)
  renaming (_*_ to _*′_; 0# to 0′)

integral : ∀ {a b} → a ≢ 𝟘 → b ≢ 𝟘 → a ⊗ b ≢ 𝟘
integral {a} {b} a≢0 b≢0 ab≡0 = a≢0 (begin
  a              ≡⟨ sym (*-identityʳ a) ⟩
  a ⊗ 𝟙          ≡⟨ cong (a ⊗_) (sym (proj₂ (inverse b b≢0))) ⟩
  a ⊗ (b ⊗ b′)   ≡⟨ sym (*-assoc a b b′) ⟩
  (a ⊗ b) ⊗ b′   ≡⟨ cong (_⊗ b′) ab≡0 ⟩
  𝟘 ⊗ b′         ≡⟨ zeroˡ b′ ⟩
  𝟘              ∎)
  where b′ = proj₁ (inverse b b≢0)
