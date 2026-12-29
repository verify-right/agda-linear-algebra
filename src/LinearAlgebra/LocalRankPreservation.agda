{-# OPTIONS --safe --without-K #-}
-- Local rank preservation for a finite family (wᵢ) of vectors over a discrete field.
--
-- Let Rel = { c ∈ F^n | Σ cᵢ wᵢ = 0 } and W_{≤k} the span of the circuits of Rel with at most
-- k+1 nonzero entries.  For every c supported on a set A of at most k+1 indices
--     Σ cᵢ wᵢ = 0   ⇔   c ∈ W_{≤k}   (that is, Σ cᵢ π(eᵢ) = 0 in F^n / W_{≤k}).
-- So (wᵢ)_{i∈A} and (π eᵢ)_{i∈A} have the same linear relations, hence the same independent
-- subfamilies and the same rank (rank = size of a maximal independent subfamily).  The numerical
-- identity rank = |A| - dim(relations) is not used, so no rank-nullity theorem is needed.
--
-- The map f c = Σ cᵢ wᵢ enters only through its linearity laws.
-- Source statement: N13 of ATG-PAPERS-02-24-25-40-REVIEWED.md; it is the finite-support case
-- of the circuit basis of the cycle space of a representable matroid (Oxley, Matroid Theory, §1.1).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
module LinearAlgebra.LocalRankPreservation {F : Set}
  {_⊕_ _⊗_ : F → F → F} {⊖_ : F → F} {𝟘 𝟙 : F}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : Decidable {A = F} _≡_)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  {V : Set} {_+V_ : V → V → V} {_·V_ : F → V → V} {0V : V}
  (0+0 : 0V +V 0V ≡ 0V) (·0 : ∀ a → a ·V 0V ≡ 0V)
  {n : ℕ} (f : (Fin n → F) → V)
  (f-zero : f (λ _ → 𝟘) ≡ 0V)
  (f-cong : ∀ {c d} → (∀ i → c i ≡ d i) → f c ≡ f d)
  (f-add : ∀ c d → f (λ i → c i ⊕ d i) ≡ f c +V f d)
  (f-scale : ∀ a c → f (λ i → a ⊗ c i) ≡ a ·V f c) where

-- the relations of the family
Rel : (Fin n → F) → Set
Rel c = f c ≡ 0V

import LinearAlgebra.CircuitDecomposition as CD
private
  module C = CD isField _≟_ inverse Rel
    f-zero
    (λ {c} {d} rc rd → trans (f-add c d) (trans (cong₂ _+V_ rc rd) 0+0))
    (λ a {c} rc → trans (f-scale a c) (trans (cong (a ·V_) rc) (·0 a)))
    (λ e rc → trans (sym (f-cong e)) rc)

module _ (smaller? : ∀ c → Rel c → Dec (C.Smaller c)) where

  -- span of the circuits of rank ≤ k (support ≤ k+1)
  W≤ : ℕ → (Fin n → F) → Set
  W≤ = C.W smaller?

  -- N13: on vectors with support of size ≤ k+1 the relations of (wᵢ) are exactly W_{≤k}
  local-relations : ∀ {k c} → C.nnz smaller? c ≤ suc k → (Rel c → W≤ k c) × (W≤ k c → Rel c)
  local-relations = C.local-kernel smaller?

  -- the same for c supported on a set A of at most k+1 indices
  size : ∀ {m} → (Fin m → Bool) → ℕ
  size {zero} A = 0
  size {suc m} A = (if A zero then 1 else 0) + size (λ i → A (suc i))

  nnz-≤-size : ∀ {m} {c : Fin m → F} (A : Fin m → Bool) → (∀ i → c i ≢ 𝟘 → A i ≡ true) → C.nnz smaller? c ≤ size A
  nnz-≤-size {zero} A s = z≤n
  nnz-≤-size {suc m} {c} A s = +-mono-≤ (head (c zero ≟ 𝟘) (A zero) (s zero)) (nnz-≤-size (λ i → A (suc i)) (λ i → s (suc i)))
    where
    open import Data.Nat.Properties using (+-mono-≤)
    head : (d : Dec (c zero ≡ 𝟘)) (a : Bool) → (c zero ≢ 𝟘 → a ≡ true) → (if does d then 0 else 1) ≤ (if a then 1 else 0)
    head (yes _) a h = z≤n
    head (no ne) a h rewrite h ne = s≤s z≤n

  local-relations-on : ∀ {k c} (A : Fin n → Bool) → size A ≤ suc k → (∀ i → c i ≢ 𝟘 → A i ≡ true) →
    (Rel c → W≤ k c) × (W≤ k c → Rel c)
  local-relations-on A le s = local-relations (≤-trans (nnz-≤-size A s) le)
    where open import Data.Nat.Properties using (≤-trans)
