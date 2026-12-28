{-# OPTIONS --safe --without-K #-}
-- Semicontinuity under specialization to a finite field, in terms of the computed rank.
--
-- For a ring homomorphism f : R → 𝔽_q:
--   * a lower bound on rank (f ∘ M) gives a nonzero minor of M over R (`rank-lift`);
--   * a lower bound dim(col A ∩ col B) ≥ k over R (no minor of size p+r−k+1 of [A | B]) gives
--     rank (f ∘ [A | B]) ≤ p + r − k (`intersection-rank-usc`).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankSemicontinuity {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {a ℓa} (R : CommutativeRing a ℓa)
  (f : CommutativeRing.Carrier R → Fin q)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R)
          (CommutativeRing.rawRing (record { isCommutativeRing = isField })) f) where

open import Data.Nat.Base using (_+_; _∸_; _≤_)
open import Data.Fin.Properties using (_≟_)
open import Function.Bundles using (module Equivalence)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; module Solve)
open import LinearAlgebra.MinorRank isField inverse nontrivial using (rank≥⇒minor)
open import LinearAlgebra.IntersectionRank isField inverse nontrivial using (Rk; Rk⇔rank)
import Data.Nat.Properties as ℕP
open import Matrix.MinorLifting R (record { isCommutativeRing = isField }) f hom using (has-minor-lifts)
open import Matrix.IntersectionSemicontinuity R (record { isCommutativeRing = isField }) f hom using (RkR; IntDimR; intersection-usc)
open import Matrix.Concat using (hcat)

rank-lift : ∀ {m n} s (M : Fin m → Fin n → CommutativeRing.Carrier R) →
  s ≤ Solve.rank (λ i j → f (M i j)) → RkR s M
rank-lift s M le = has-minor-lifts s M (rank≥⇒minor s (λ i j → f (M i j)) le)

intersection-rank-usc : ∀ {n p r} k (A : Fin n → Fin p → CommutativeRing.Carrier R) (B : Fin n → Fin r → CommutativeRing.Carrier R) →
  IntDimR k A B → Solve.rank (λ i j → f (hcat A B i j)) ≤ p + r ∸ k
intersection-rank-usc {p = p} {r} k A B h = ℕP.≮⇒≥ (λ lt → h (rank-lift _ (hcat A B) lt))
