{-# OPTIONS --safe --without-K #-}

-- Pulling a tensor back along one function per leg.
--
-- For σ : Fin e → Fin d the matrix with entries δ(σ j , i) selects coordinates.
-- A family of these matrices acts by composition with the functions (`act-graph`),
-- so every such pullback T ∘ σ is a restriction of T (`restricts-pull`).
-- Permutations, repeated coordinates and blocks of coordinates are examples.
-- In the bicategory of spans of finite sets, σ is the span e ← e → d.
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.Reindex {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (trans; refl)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Tensor.Finite R
open import Tensor.Restriction R

data Legs : Shape → Shape → Set where
  []  : Legs [] []
  _∷_ : ∀ {e d es ds} → (Fin e → Fin d) → Legs es ds → Legs (e ∷ es) (d ∷ ds)

at : ∀ {es ds} → Legs es ds → Index es → Index ds
at []       tt       = tt
at (σ ∷ σs) (j , js) = σ j , at σs js

graph : ∀ {es ds} → Legs es ds → Maps es ds
graph []       = []
graph (σ ∷ σs) = (λ j → I (σ j)) ∷ graph σs

act-graph : ∀ {es ds} (σs : Legs es ds) (T : Tensor ds) → act (graph σs) T ≈ᵗ T ∘ at σs
act-graph []       T tt       = refl
act-graph (σ ∷ σs) T (j , js) = trans (delta-left (σ j) (λ i → act (graph σs) (tail-at T i) js)) (act-graph σs (tail-at T (σ j)) js)

restricts-pull : ∀ {es ds} (σs : Legs es ds) (T : Tensor ds) → Restricts T (T ∘ at σs)
restricts-pull σs T = restricts (graph σs) (act-graph σs T)
