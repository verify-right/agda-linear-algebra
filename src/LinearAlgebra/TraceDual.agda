{-# OPTIONS --safe --without-K #-}
-- Interpolation expresses the identity as a sum of translated traces.
-- Expanding the multipliers in fixed coordinates yields reconstruction.
open import Data.Nat.Base using (ℕ)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.TraceDual {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (ring : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (σ : A → A) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) where
open import Algebra.Bundles using (CommutativeRing)
private
  R : CommutativeRing _ _
  R = record { isCommutativeRing = ring }
open CommutativeRing R hiding (refl; sym; trans; ring; zero)
open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribʳ-sum)
open import LinearAlgebra.CyclicTrace ring σ σ0 σ1 add mul
open Orbit f
open C using (Span; eval; scale; plus; change)

Tr : A → A
Tr = tr (suc f)

private
  module L (x : A) = C.Relation (λ i → orbit i x)

  eval-tr : ∀ a x → L.value x (λ i → orbit i a) ≡ Tr (a * x)
  eval-tr a x = trans (sum-cong-≋ {n = suc f} (λ i → sym (pow-product (toℕ i) a x))) (orbit-sum (suc f) (a * x))

module Pairing (sep : C.Separates zero) where
  radical-zero : ∀ x → (∀ y → Tr (y * x) ≡ 0#) → x ≡ 0#
  radical-zero x h = L.independent x (λ y → trans (eval-tr y x) (h y)) zero sep

  module _ (test : ∀ a → Dec (a ≡ 0#)) where
    private
      find : ∀ x {u} → Span u → L.value x u ≢ 0# → ∃ λ y → Tr (y * x) ≢ 0#
      find x (eval y) ne = y , λ eq → ne (trans (eval-tr y x) eq)
      find x (change eq h) ne = find x h λ e → ne (trans (sym (L.respects x eq)) e)
      find x (scale a {u} h) ne = find x h λ e →
        ne (trans (L.linear x a u) (trans (cong (a *_) e) (zeroʳ _)))
      find x (plus {u} {v} h g) ne with test (L.value x u)
      ... | no nz = find x h nz
      ... | yes eq = find x g λ e → ne (trans (L.additive x u v)
        (trans (cong₂ _+_ eq e) (+-identityˡ _)))

    witness : ∀ x → x ≢ 0# → ∃ λ y → Tr (y * x) ≢ 0#
    witness x ne with C.select zero sep
    ... | u , h , pick = find x h λ e → ne (trans (sym (pick (λ i → orbit i x))) e)
