{-# OPTIONS --safe --without-K #-}
-- Matrix form of multiplicative Hilbert 90 over a finite field: a nonsingular matrix of fixed vectors.
--
-- K = 𝔽_q, σ of exact order d = f + 1 (`cycle`, `Shorter`), A an n × n cocycle with F_A^d = id,
-- F_A(x) = A·σ(x). There is an n × n matrix C with det C ≠ 0 whose columns are F_A-fixed, i.e. A·σ(C) = C
-- (`fixed-basis`); then A = C·σ(C)⁻¹ is a coboundary.
-- Proof. The traces trow d (x·e_j) are fixed (`descended-fixed`). By `LinearAlgebra.FrobeniusDescentSpan`
-- no nonzero row annihilates all of them, so the matrix W with these n·q rows has rank n
-- (`LinearAlgebra.ReducedEchelon.Finite.full-row-rank`), hence a nonzero n × n minor
-- (`LinearAlgebra.MinorRank.rank≥⇒minor`) at rows i and columns j. Selecting columns j multiplies by a
-- 0/1 matrix, so det (rows i of W) ≠ 0 as well (`Matrix.Determinant.det-mul`); transposing gives C.
-- References: J.-P. Serre, Local Fields, Ch. X §1, Prop. 3 (H¹(G, GLₙ(L)) = 1 for cyclic Galois L/K);
--   S. Lang, Algebra, rev. 3rd ed., Ch. VI, Thm. 10.1 (Hilbert 90, additive and multiplicative).
-- The proof here is by rank over a finite field, not by Lang's independence argument with explicit θ.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) (n : ℕ) where

open import Data.Nat.Base using (zero; suc) renaming (_*_ to _*ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; combine; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂; Σ; _×_)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot; _≐_; module Solve)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; zeroˡ) renaming (Carrier to K)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-sym; _ᵀ; rank-transpose)
open import LinearAlgebra.ReducedEchelon.Finite isField inverse nontrivial using (full-row-rank)
open import LinearAlgebra.MinorRank isField inverse nontrivial using (rank≥⇒minor)
import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul as C
open import LinearAlgebra.FrobeniusDescentCocycle isField inverse nontrivial σ σ0 σ1 add mul f n
  using (applyA; iterateF; trow; descended-fixed)
open import LinearAlgebra.FrobeniusDescentSpan isField inverse nontrivial σ σ0 σ1 add mul f n using (annihilator-trivial)
open import Matrix.Determinant Field using (det; det-mul; det-cong)
open import Matrix.Determinant.Transpose Field using (det-transpose)
open import Matrix.Base (CommutativeRing.semiring Field) using (_·_; delta-right; I)

module _ (cycle : ∀ x → C.pow (suc f) x ≡ x) (short : C.Orbit.Shorter f) (A : Matrix n n)
  (period : ∀ x → iterateF A (suc f) x ≐ x) where

  -- The traces of x·e_j, x ∈ K, j < n, indexed by Fin (n·q).
  W : Matrix (n *ℕ q) n
  W k = trow A (suc f) (λ i → proj₂ (remQuot {n} q k) * Id n (proj₁ (remQuot {n} q k)) i)

  W-fixed : ∀ k → applyA A (W k) ≐ W k
  W-fixed k = descended-fixed A (suc f) period (λ i → proj₂ (remQuot {n} q k) * Id n (proj₁ (remQuot {n} q k)) i)

  -- No nonzero row is orthogonal to every W k.
  W-trivial : ∀ v → (∀ k → dot (W k) v ≡ 0#) → ∀ i → v i ≡ 0#
  W-trivial v h = annihilator-trivial cycle short A v ann
    where
    ann : ∀ j x → dot v (trow A (suc f) (λ i → x * Id n j i)) ≡ 0#
    ann j x = trans (dot-sym v _) (trans (cong (λ p → dot (trow A (suc f) (λ i → proj₂ p * Id n (proj₁ p) i)) v)
      (sym (remQuot-combine {n} {q} j x))) (h (combine {n} {q} j x)))

  rank-W : Solve.rank W ≡ n
  rank-W = trans (rank-transpose (W ᵀ)) (full-row-rank (W ᵀ) W-trivial)

  -- Selecting columns multiplies by a 0/1 matrix, so a nonzero minor gives a nonzero determinant.
  nonzero-full : ∀ (X : Matrix n n) (j : Fin n → Fin n) → det (λ a b → X a (j b)) ≢ 0# → det X ≢ 0#
  nonzero-full X j nz z = nz (trans (det-cong {M = λ a b → X a (j b)} {N = X · P} (λ a b → sym (select a b)))
    (trans (det-mul X P) (trans (cong (_* det P) z) (zeroˡ _))))
    where
    P : Matrix n n
    P l b = I l (j b)
    select : ∀ a b → (X · P) a b ≡ X a (j b)
    select a b = delta-right (j b) (X a)

  FixedBasis : Set
  FixedBasis = Σ (Matrix n n) λ Cm → det Cm ≢ 0# × (∀ b → applyA A (λ a → Cm a b) ≐ (λ a → Cm a b))

  build : ∀ (i : Fin n → Fin (n *ℕ q)) (j : Fin n → Fin n) → det (λ a b → W (i a) (j b)) ≢ 0# → FixedBasis
  build i j nz = (λ a b → W (i b) a) , nz-C , (λ b → W-fixed (i b))
    where
    X : Matrix n n
    X a b = W (i a) b
    nz-C : det (λ a b → W (i b) a) ≢ 0#
    nz-C z = nonzero-full X j nz (trans (sym (det-transpose X)) z)

  -- Matrix Hilbert 90 over 𝔽_q: a nonsingular matrix of F_A-fixed columns, A·σ(C) = C.
  fixed-basis : FixedBasis
  fixed-basis = unpack (rank≥⇒minor n W (NP.≤-reflexive (sym rank-W)))
    where
    unpack : Σ _ (λ i → Σ _ (λ j → det (λ a b → W (i a) (j b)) ≢ 0#)) → FixedBasis
    unpack (i , j , nz) = build i j nz
