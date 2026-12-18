{-# OPTIONS --safe --without-K #-}
-- Hankel matrices of a matrix-generated sequence have rank at most n.
--
-- For an n × n matrix A and vectors u, v over a finite field, let
-- sₖ = u·Aᵏ·v (`Matrix.KrylovSequence`) and let H be any finite Hankel
-- matrix H_ij = s_{i+j} (`hankel`, N × M). Then
--     H = L · K,   L_i = u·Aⁱ (rows `lkry i`),  K_{r j} = (Aʲ v)_r,
-- (`hankel-factors`), so rank H ≤ rank K ≤ n (`hankel-rank`), for all N, M.
-- This is the easy direction of Kronecker's theorem: a sequence with a
-- state-space realization of dimension n has Hankel rank ≤ n. The
-- factorization uses `LinearAlgebra.EncodeLinear.dot-dot` as the
-- adjointness (Aᵀx)·y = x·(Ay) and `LinearAlgebra.RankMono.rank-product`.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
--   University Press, 2013, Section 3.3 (Krylov sequences); L. Kronecker's
--   theorem on rational generating functions as in R. P. Stanley,
--   Enumerative Combinatorics, Vol. 1, 2nd ed., Section 4.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Matrix.HankelRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {n : ℕ} (A : Fin n → Fin n → Fin q) (u v : Fin n → Fin q)
  where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _+_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Row; Matrix; dot; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (comb)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong)
open import Matrix.Krylov isField inverse nontrivial A v using (kry)

-- Left Krylov rows u·Aⁱ.
lkry : ℕ → Row n
lkry zero = u
lkry (suc i) k = dot (lkry i) (λ j → A j k)

-- sₖ = u·Aᵏ·v.
s : ℕ → Fin q
s k = dot u (kry k)

lkry-kry : ∀ i j → dot (lkry i) (kry j) ≡ s (i + j)
lkry-kry zero j = refl
lkry-kry (suc i) j =
  trans (sym (dot-dot (lkry i) A (kry j)))
    (trans (lkry-kry i (suc j)) (cong s (ℕP.+-suc i j)))

-- The N × M Hankel matrix of s.
hankel : ∀ N M → Matrix N M
hankel N M i j = s (toℕ i + toℕ j)

L : ∀ N → Matrix N n
L N i = lkry (toℕ i)

K : ∀ M → Matrix n M
K M r j = kry (toℕ j) r

hankel-factors : ∀ N M i j → comb (L N i) (K M) j ≡ hankel N M i j
hankel-factors N M i j = lkry-kry (toℕ i) (toℕ j)

hankel-rank : ∀ N M → Solve.rank (hankel N M) ≤ n
hankel-rank N M = ℕP.≤-trans (ℕP.≤-reflexive (sym (rank-cong (hankel-factors N M))))
  (ℕP.≤-trans (rank-product (L N) (K M)) (rank≤rows (K M)))

------------------------------------------------------------------------
-- Finite-prefix converse.
--
-- `hankel M (L+1)` has rows (s_j, …, s_{j+L}) for j < M. If its rank is at
-- most L, some nonzero c ∈ 𝔽^{L+1} satisfies Σᵢ cᵢ s_{i+j} = 0 for all
-- j < M (`hankel-dependence`): a relation of length ≤ L that holds on the
-- first M + L terms only. It says nothing about later terms, and cₗ may be 0
-- (the relation may be shorter). Turning it into a connection polynomial
-- of `Algebra.Polynomial.LinearRecurrence` and extending it to an infinite
-- sequence needs M large enough (M ≥ 2L terms determine the minimal
-- recurrence, `RecurrenceSynthesis.synthesize`); that step is not proved.

open import Data.Nat.Base using (_<_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Kernel)
open import LinearAlgebra.WideKernel isField inverse nontrivial using (rank-deficient-kernel)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open CommutativeRing Field using (0#)

hankel-dependence : ∀ M L → Solve.rank (hankel M (suc L)) ≤ L →
  Σ (Row (suc L)) λ c → (∀ j → dot (λ i → s (toℕ j + toℕ i)) c ≡ 0#) × Σ (Fin (suc L)) λ i → c i ≢ 0#
hankel-dependence M L le with rank-deficient-kernel (hankel M (suc L)) (ℕ.s≤s le)
... | c , ker , i , nz = c , ker , i , nz

-- A sequence u·Aʲ·v with A of size n satisfies a nonzero relation of
-- length n on every finite prefix (a prefix form of Cayley–Hamilton).
realization-dependence : ∀ M →
  Σ (Row (suc n)) λ c → (∀ j → dot (λ i → s (toℕ j + toℕ i)) c ≡ 0#) × Σ (Fin (suc n)) λ i → c i ≢ 0#
realization-dependence M = hankel-dependence M n (hankel-rank M (suc n))
