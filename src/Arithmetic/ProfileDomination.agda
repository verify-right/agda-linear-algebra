{-# OPTIONS --safe --without-K #-}
-- Profile-retaining bounds: componentwise domination of types and its scalar projections.
--
-- A bound on the total length of a perturbation, such as `HN.NestedLength.Δ-bound`
-- (Δ(S) ≤ length(L′/L)), forgets how the length is distributed over invariant factors. The
-- profile-retaining form compares whole types componentwise,
--     α ≤* β   iff   αᵢ ≤ βᵢ for every i,
-- which is what an inclusion of finite modules gives: if A ⊆ B then the i-th largest invariant of A is
-- at most that of B. This module proves that componentwise domination implies every scalar statement we
-- use — prefix sums (`≤*⇒prefix`), degree (`≤*⇒deg`), excess (`≤*⇒excess`) and truncated sums
-- (`≤*⇒trunc`) — so the existing scalar budgets are projections of the profile statement.
-- The converse fails, and the three orders must stay apart: `prefix-not-componentwise` exhibits
-- α = (1,1) and β = (2,0) with P k α ≤ P k β for every k and equal degrees, hence α ≼ β, while α ≤* β
-- is false in the second component. Majorization additionally demands equal degrees, which componentwise
-- domination does not (`≤*⇒deg` gives only an inequality), so neither order refines the other.
-- The module-level input — that the quotients (L′∩S)/(L∩S) for S ⊆ T embed in one another — is not
-- proved here; it is the same kind of certificate as in `Arithmetic.ExactSequenceSandwich`.
module Arithmetic.ProfileDomination where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _⊓_; _⊔_; 0ℤ; +≤+; -[1+_]) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.Legendre using (excess)
open import Arithmetic.ConvexFunctional using (trunc)

-- Componentwise domination.
_≤*_ : List ℤ → List ℤ → Set
_≤*_ = Pointwise _≤ᶻ_

≤*⇒prefix : ∀ {a b} → a ≤* b → ∀ k → P k a ≤ᶻ P k b
≤*⇒prefix p zero = ZP.≤-refl
≤*⇒prefix [] (suc k) = ZP.≤-refl
≤*⇒prefix (x≤y ∷ p) (suc k) = ZP.+-mono-≤ x≤y (≤*⇒prefix p k)

≤*⇒deg : ∀ {a b} → a ≤* b → T a ≤ᶻ T b
≤*⇒deg [] = ZP.≤-refl
≤*⇒deg (x≤y ∷ p) = ZP.+-mono-≤ x≤y (≤*⇒deg p)

≤*⇒excess : ∀ {a b} → a ≤* b → ∀ t → excess t a ≤ᶻ excess t b
≤*⇒excess [] t = ZP.≤-refl
≤*⇒excess {x ∷ _} {y ∷ _} (x≤y ∷ p) t =
  ZP.+-mono-≤ (ZP.⊔-mono-≤ (ZP.+-monoˡ-≤ (- t) x≤y) ZP.≤-refl) (≤*⇒excess p t)
  where open import Data.Integer.Base using (-_)

≤*⇒trunc : ∀ {a b} → a ≤* b → ∀ t → trunc t a ≤ᶻ trunc t b
≤*⇒trunc [] t = ZP.≤-refl
≤*⇒trunc (x≤y ∷ p) t = ZP.+-mono-≤ (ZP.⊓-mono-≤ x≤y ZP.≤-refl) (≤*⇒trunc p t)

-- Transitivity and the length constraint come from Pointwise.
≤*-trans : ∀ {a b c} → a ≤* b → b ≤* c → a ≤* c
≤*-trans [] [] = []
≤*-trans (p ∷ ps) (q ∷ qs) = ZP.≤-trans p q ∷ ≤*-trans ps qs

≤*-length : ∀ {a b} → a ≤* b → length a ≡ length b
≤*-length [] = PE.refl
≤*-length (_ ∷ p) = PE.cong suc (≤*-length p)

------------------------------------------------------------------------
-- The orders are different

private
  α β : List ℤ
  α = + 1 ∷ + 1 ∷ []
  β = + 2 ∷ + 0 ∷ []

-- α is majorized by β: equal degrees and dominated prefix sums.
example-degrees : T α ≡ T β
example-degrees = PE.refl

example-prefix : ∀ k → P k α ≤ᶻ P k β
example-prefix zero = ZP.≤-refl
example-prefix (suc zero) = toWitness {a? = _ ZP.≤? _} _
  where open import Relation.Nullary.Decidable using (toWitness)
example-prefix (suc (suc k)) = ZP.≤-reflexive
  (PE.trans (PE.cong (λ z → + 1 + (+ 1 + z)) (P-[] k)) (PE.sym (PE.cong (λ z → + 2 + (+ 0 + z)) (P-[] k))))
  where P-[] : ∀ k → P k [] ≡ 0ℤ
        P-[] zero = PE.refl
        P-[] (suc k) = PE.refl

-- But α ≤* β fails: the second entry of β is smaller.
prefix-not-componentwise : ¬ (α ≤* β)
prefix-not-componentwise (_ ∷ (+≤+ () ∷ _))

------------------------------------------------------------------------
-- The profile-retaining perturbation budget

-- σ, τ and ρ are the types of (L′∩S)/(L∩S), (L′∩T)/(L∩T) and L′/L for S ⊆ T. The inclusions of the
-- first two quotients into one another and into the third give componentwise domination; that is the
-- certificate, supplied by module theory, not proved here.
record ProfileBudget (σ τ ρ : List ℤ) : Set where
  field
    small : σ ≤* τ
    large : τ ≤* ρ

  chain : σ ≤* ρ
  chain = ≤*-trans small large

  -- Scalar projections: the length statements of `HN.NestedLength.Δ-mono` and `Δ-bound`.
  degree-mono : T σ ≤ᶻ T τ
  degree-mono = ≤*⇒deg small

  degree-bound : T σ ≤ᶻ T ρ
  degree-bound = ≤*⇒deg chain

  -- Refinements the length statements lose: every prefix sum, every excess and every truncated sum of
  -- the perturbation is bounded by that of the ambient quotient, not merely the total.
  prefix-bound : ∀ k → P k σ ≤ᶻ P k ρ
  prefix-bound = ≤*⇒prefix chain

  excess-bound : ∀ t → excess t σ ≤ᶻ excess t ρ
  excess-bound = ≤*⇒excess chain

  trunc-bound : ∀ t → trunc t σ ≤ᶻ trunc t ρ
  trunc-bound = ≤*⇒trunc chain
