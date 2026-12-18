{-# OPTIONS --safe --without-K #-}
-- The rank of a matrix over a finite field is its determinantal rank, with minors taken at arbitrary index functions.
--
-- `LinearAlgebra.RankMinors` proves that rank A is the largest r with a nonzero r × r minor at index words (vectors).
-- Here the same statement is given for index functions i : Fin r → Fin m, j : Fin r → Fin n, the form used by
-- `Matrix.MinorLifting` and `Matrix.IntersectionSemicontinuity`:
--   r ≤ rank M  ⇔  some minor det (M (i a) (j b)) is nonzero          (`rank≥⇔minor`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.MinorRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.RankMinors isField inverse nontrivial using (module Minors; minor)
open CommutativeRing Field using (0#)
open import Matrix.Determinant Field using (det; det-cong)

-- r ≤ rank M gives a nonzero r × r minor.
rank≥⇒minor : ∀ {m n} r (M : Matrix m n) → r ≤ Solve.rank M →
  Σ (Fin r → Fin m) λ i → Σ (Fin r → Fin n) λ j → det (λ a b → M (i a) (j b)) ≢ 0#
rank≥⇒minor r M le = go (Minors.nonzero-minor≤ M (subst (r ≤_) (Minors.rank-pivots M) le))
  where
  go : (Σ (Vec (Fin _) r) λ T → Σ (Vec (Fin _) r) λ S → minor M T S ≢ 0#) →
       Σ (Fin r → Fin _) λ i → Σ (Fin r → Fin _) λ j → det (λ a b → M (i a) (j b)) ≢ 0#
  go (T , S , nz) = lookup T , lookup S , nz

-- A nonzero r × r minor gives r ≤ rank M.
minor⇒rank≥ : ∀ {m n} r (M : Matrix m n) (i : Fin r → Fin m) (j : Fin r → Fin n) →
  det (λ a b → M (i a) (j b)) ≢ 0# → r ≤ Solve.rank M
minor⇒rank≥ r M i j nz = Minors.nonzero⇒≤rank M (tabulate i) (tabulate j)
  (λ z → nz (trans (det-cong (λ a b → cong₂′ a b)) z))
  where
  cong₂′ : ∀ a b → M (i a) (j b) ≡ M (lookup (tabulate i) a) (lookup (tabulate j) b)
  cong₂′ a b = trans (cong (λ x → M x (j b)) (sym (lookup∘tabulate i a))) (cong (M (lookup (tabulate i) a)) (sym (lookup∘tabulate j b)))
