{-# OPTIONS --safe --without-K #-}
-- Executable clients of the finite linear constraint modules, over the field (Bool, xor, ∧).
--   * `FiniteFieldTransport` turns it into a field on Fin 2;
--   * `HidingCertificate.decide` and `PresentationEquality.decide` run by computation.
module LinearAlgebra.FiniteConstraintExamples where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Algebra.Bundles using (module CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (2↔Bool; _≟_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Properties.Inverse using (↔-sym)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

private
  inverseᵇ : ∀ x → x ≢ false → ∃ λ y → x ∧ y ≡ true
  inverseᵇ true _ = true , refl
  inverseᵇ false ne = ⊥-elim (ne refl)

  nontrivialᵇ : true ≢ false
  nontrivialᵇ ()

open import LinearAlgebra.FiniteFieldTransport (CommutativeRing.isCommutativeRing xor-∧-commutativeRing) inverseᵇ nontrivialᵇ (↔-sym 2↔Bool)
  using (isField; inverse; nontrivial; 𝟘; 𝟙)
open import LinearAlgebra.PresentationEquality isField nontrivial _≟_ inverse using (decide)

private
  which : ∀ {a b} {X : Set a} {Y : Set b} → X ⊎ Y → Bool
  which (inj₁ _) = true
  which (inj₂ _) = false

  parity : Fin 1 → Fin 2 → Fin 2
  parity _ _ = 𝟙

  parity-twice : Fin 2 → Fin 2 → Fin 2
  parity-twice _ _ = 𝟙

  first : Fin 1 → Fin 2 → Fin 2
  first _ zero = 𝟙
  first _ (suc zero) = 𝟘

-- x₀ + x₁ = 0 stated once or twice is the same relation; x₀ = 0 is a different one.
repeated-equation : which (decide parity parity-twice) ≡ true
repeated-equation = refl

different-relation : which (decide parity first) ≡ false
different-relation = refl
