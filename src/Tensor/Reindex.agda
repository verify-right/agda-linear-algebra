{-# OPTIONS --safe --without-K #-}

-- Pulling a tensor back along one function per leg.
--
-- For σ : Fin e → Fin d the matrix with entries δ(σ j , i) selects coordinates.
-- A family of these matrices acts by composition with the functions (`act-graph`),
-- so a tensor whose entries are those of T read through σ is a restriction of T
-- (`restricts-along`). Permutations, regroupings, repeated coordinates and blocks of
-- coordinates are examples.
--
-- Families of functions compose legwise and `at` preserves identity and composition
-- (`at-id`, `at-∘`). In the bicategory of spans of finite sets, σ is the span e ← e → d.
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.Reindex {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (_≈_; trans; refl)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (refl to ≡-refl)
open import Tensor.Finite R
open import Tensor.Restriction R

data Legs : Shape → Shape → Set where
  []  : Legs [] []
  _∷_ : ∀ {e d es ds} → (Fin e → Fin d) → Legs es ds → Legs (e ∷ es) (d ∷ ds)

private variable
  es ds fs : Shape

at : Legs es ds → Index es → Index ds
at []       tt       = tt
at (σ ∷ σs) (j , js) = σ j , at σs js

graph : Legs es ds → Maps es ds
graph []       = []
graph (σ ∷ σs) = (λ j → I (σ j)) ∷ graph σs

act-graph : (σs : Legs es ds) (T : Tensor ds) → act (graph σs) T ≈ᵗ T ∘ at σs
act-graph []       T tt       = refl
act-graph (σ ∷ σs) T (j , js) = trans (delta-left (σ j) (λ i → act (graph σs) (tail-at T i) js)) (act-graph σs (tail-at T (σ j)) js)

restricts-along : (σs : Legs es ds) {S : Tensor ds} {T : Tensor es} →
  (∀ j → S (at σs j) ≈ T j) → Restricts S T
restricts-along σs {S} e = restricts (graph σs) λ j → trans (act-graph σs S j) (e j)

restricts-pull : (σs : Legs es ds) (T : Tensor ds) → Restricts T (T ∘ at σs)
restricts-pull σs T = restricts-along σs λ _ → refl

------------------------------------------------------------------------
-- First leg, remaining legs, and uniqueness

first : ∀ {e d} → Legs (e ∷ es) (d ∷ ds) → Fin e → Fin d
first (σ ∷ _) = σ

rest : ∀ {e d} → Legs (e ∷ es) (d ∷ ds) → Legs es ds
rest (_ ∷ σs) = σs

at-η : ∀ {e d} (σs : Legs (e ∷ es) (d ∷ ds)) j js → at σs (j , js) ≡ (first σs j , at (rest σs) js)
at-η (_ ∷ _) j js = ≡-refl

------------------------------------------------------------------------
-- Identity and composition

idLegs : ∀ ds → Legs ds ds
idLegs []       = []
idLegs (d ∷ ds) = id ∷ idLegs ds

infixr 9 _∘ˡ_
_∘ˡ_ : Legs es ds → Legs fs es → Legs fs ds
[]       ∘ˡ []       = []
(σ ∷ σs) ∘ˡ (τ ∷ τs) = σ ∘ τ ∷ σs ∘ˡ τs

at-id : ∀ ds (j : Index ds) → at (idLegs ds) j ≡ j
at-id []       tt       = ≡-refl
at-id (d ∷ ds) (j , js) = cong (j ,_) (at-id ds js)

at-∘ : (σs : Legs es ds) (τs : Legs fs es) (j : Index fs) → at (σs ∘ˡ τs) j ≡ at σs (at τs j)
at-∘ []       []       tt       = ≡-refl
at-∘ (σ ∷ σs) (τ ∷ τs) (j , js) = cong (σ (τ j) ,_) (at-∘ σs τs js)
