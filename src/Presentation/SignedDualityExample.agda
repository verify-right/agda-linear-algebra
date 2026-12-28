{-# OPTIONS --safe --without-K #-}
-- Signed duality over F₃ detects sign errors.
-- R = {(x,y) | x = y} is presented by A = [1], B = [2] (= [−1]). Then
--   (1,1) ∈ D(R)   by the witness λ = [1],  since u = Aᵀλ = 1 and −Bᵀλ = −2 = 1;
--   (1,2) ∉ D(R)   (the pair a sign-blind dual would admit): x = y = 1 ∈ R gives x·u = 1 ≠ 2 = y·v.
module Presentation.SignedDualityExample where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim; ⊥)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Ring.FiniteTable using (modular; laws?; ring)

F₃ : CommutativeRing 0ℓ 0ℓ
F₃ = ring (modular 2) (from-yes (laws? (modular 2)))

open CommutativeRing F₃ using (isCommutativeRing) renaming (_*_ to _⊗_; 1# to 𝟙; 0# to 𝟘)

inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
inverse fz ¬z = ⊥-elim (¬z refl)
inverse (fs fz) _ = fs fz , refl
inverse (fs (fs fz)) _ = fs (fs fz) , refl

nontrivial : 𝟙 ≢ 𝟘
nontrivial ()

open import Presentation.SignedDuality isCommutativeRing inverse nontrivial

A B : Fin 1 → Fin 1 → Fin 3
A _ _ = fs fz
B _ _ = fs (fs fz)

-- The positive example.
dual-1-1 : Dual A B (λ _ → fs fz) (λ _ → fs fz)
dual-1-1 = dual-sound A B (λ _ → fs fz) (λ _ → fs fz) ((λ _ → fs fz) , (λ _ → refl) , (λ _ → refl))

-- The sign-blind pair is rejected.
not-dual-1-2 : Dual A B (λ _ → fs fz) (λ _ → fs (fs fz)) → ⊥
not-dual-1-2 d with d (λ _ → fs fz) (λ _ → fs fz) (λ _ → refl)
... | ()
