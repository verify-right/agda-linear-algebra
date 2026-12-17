{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FixedField {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (ring : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (σ : A → A) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b) where

-- Compare fixed scalars by their underlying values. Equality of evidence
-- is unnecessary, even when equality on the ambient ring is undecidable.
import Data.Empty
open import Algebra.Bundles using (RawRing; CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingMonomorphism)
import Algebra.Morphism.RingMonomorphism as Mono
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import LinearAlgebra.CyclicTrace ring σ σ0 σ1 add mul
  using (fixed-+; fixed-*; fixed-neg; fixed-inverse)
open import LinearAlgebra.CyclicTrace ring σ σ0 σ1 add mul public using (Fixed; Scalar)

private
  ambient : CommutativeRing _ _
  ambient = record { isCommutativeRing = ring }

  raw : RawRing _ _
  raw = record
    { Carrier = Scalar
    ; _≈_ = λ x y → proj₁ x ≡ proj₁ y
    ; _+_ = λ (x , p) (y , q) → (x ⊕ y) , fixed-+ p q
    ; _*_ = λ (x , p) (y , q) → (x ⊗ y) , fixed-* p q
    ; -_ = λ (x , p) → (⊖ x) , fixed-neg p
    ; 0# = 𝟘 , σ0
    ; 1# = 𝟙 , σ1
    }

  mono : IsRingMonomorphism raw (CommutativeRing.rawRing ambient) proj₁
  mono = record
    { injective = λ p → p
    ; isRingHomomorphism = record
      { -‿homo = λ _ → refl
      ; isSemiringHomomorphism = record
        { 1#-homo = refl
        ; isNearSemiringHomomorphism = record
          { *-homo = λ _ _ → refl
          ; +-isMonoidHomomorphism = record
            { ε-homo = refl
            ; isMagmaHomomorphism = record
              { homo = λ _ _ → refl
              ; isRelHomomorphism = record { cong = λ p → p }
              }
            }
          }
        }
      }
    }

scalars : CommutativeRing _ _
scalars = record { isCommutativeRing = Mono.isCommutativeRing mono ring }

inclusion : IsRingMonomorphism (CommutativeRing.rawRing scalars)
  (CommutativeRing.rawRing ambient) proj₁
inclusion = mono

open CommutativeRing scalars using (_≈_; _*_; 1#; 0#)

nontrivial : 𝟙 ≢ 𝟘 → 1# ≈ 0# → Data.Empty.⊥
nontrivial ne = ne

inverse : (∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) →
  ∀ (x : Scalar) → proj₁ x ≢ 𝟘 → ∃ λ y → x * y ≈ 1#
inverse inv (x , p) ne with inv x ne
... | y , eq = (y , fixed-inverse p eq) , eq
