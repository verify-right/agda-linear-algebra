{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FiniteTrace {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_; any?)
open import Relation.Nullary using (yes; no; ¬_; ¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; dot)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Field) using (I; delta-right; sum-cong-≋)
open import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul
open Orbit f
open import LinearAlgebra.TraceDual isField σ σ0 σ1 add mul f
open import LinearAlgebra.TraceGram isField σ σ0 σ1 add mul f using (fixed-I)

-- Over a finite carrier, failure of a shorter period produces a witness.
Minimal : Set
Minimal = ∀ (i : Fin f) → ¬ (∀ x → pow (suc (toℕ i)) x ≡ x)

search : Minimal → Shorter
search h i with any? (λ x → ¬? (x ≟ pow (suc (toℕ i)) x))
... | yes p = p
... | no none = ⊥-elim (h i go)
  where
  open import Data.Product.Base using (_,_)
  go : ∀ x → pow (suc (toℕ i)) x ≡ x
  go x with x ≟ pow (suc (toℕ i)) x
  ... | yes p = sym p
  ... | no ne = ⊥-elim (none (x , ne))

-- A redundant family is enough for the scalar reconstruction equation.
elements : Fin q → Fin q
elements x = x

enumerated : Spanning elements
enumerated = record
  { coord = λ x i → I i x
  ; scalar = λ x i → fixed-I i x
  ; expand = λ x → delta-right x elements
  }

module Compute (short : Shorter) where
  open Reconstruction (separate inverse short) elements enumerated public

-- Transport to a client with its own recursive trace definition.
module _ (T : ℕ → Fin q → Fin q) (base : ∀ x → T zero x ≡ 𝟘)
  (step : ∀ n x → T (suc n) x ≡ x ⊕ T n (σ x)) where
  private
    agree : ∀ n x → T n x ≡ tr n x
    agree zero x = base x
    agree (suc n) x = trans (step n x) (cong (x ⊕_) (agree n (σ x)))

  transfer : ∀ {m} (b c : Fin m → Fin q) →
    (∀ x → dot b (λ j → Tr (c j ⊗ x)) ≡ x) →
    ∀ x → dot b (λ j → T (suc f) (c j ⊗ x)) ≡ x
  transfer {m} b c h x = trans
    (sum-cong-≋ {n = m} (λ j → cong (b j ⊗_) (agree (suc f) (c j ⊗ x)))) (h x)
