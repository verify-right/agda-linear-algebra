{-# OPTIONS --safe --without-K #-}
-- Associativity of matrix-vector products at the level of `dot`:
--   Σᵢ (Σᵣ φᵣ Hᵣᵢ) cᵢ = Σᵣ φᵣ (Σᵢ Hᵣᵢ cᵢ),
-- so a relation c of the rows of H (H c = 0) is also annihilated by every combination φ·H of them.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.DotSwap {F : Set}
  {_⊕_ _⊗_ : F → F → F} {⊖_ : F → F} {𝟘 𝟙 : F}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : Decidable {A = F} _≡_)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_*_; *-assoc; semiring; +-commutativeMonoid)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)

dot-swap : ∀ {m n} (φ : Row m) (H : Matrix m n) (c : Row n) →
  dot (λ i → dot φ (λ r → H r i)) c ≡ dot φ (λ r → dot (H r) c)
dot-swap {m} {n} φ H c =
  trans (sum-cong-≋ {n} (λ i → *-distribʳ-sum {m} (c i) (λ r → φ r * H r i)))
 (trans (∑-comm {n} {m} (λ i r → (φ r * H r i) * c i))
        (sum-cong-≋ {m} (λ r → trans (sum-cong-≋ {n} (λ i → *-assoc (φ r) (H r i) (c i)))
                                     (sym (*-distribˡ-sum {n} (φ r) (λ i → H r i * c i))))))
