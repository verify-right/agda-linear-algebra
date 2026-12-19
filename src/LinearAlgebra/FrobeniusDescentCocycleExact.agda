{-# OPTIONS --safe --without-K #-}
-- Frobenius descent for an arbitrary cocycle, with the trace-dual pair constructed.
--
-- K = 𝔽_q, σ of exact order d = f + 1 (`cycle`, `minimal`, as in `LinearAlgebra.FrobeniusDescentExact`).
-- Let A be an n × n matrix with F_A^d = id, F_A(x) = A·σ(x). Then
--   * there is a nonsingular C with A·σ(C) = C (`LinearAlgebra.FrobeniusDescentBasis.fixed-basis`), and
--   * with the trace-dual basis b, c (`LinearAlgebra.TraceDual`), every vector satisfies
--     vₖ = Σⱼ bⱼ·(trow d (cⱼ·v))ₖ: v is a K-combination of F_A-fixed vectors (`descent`).
-- The case A = I is `LinearAlgebra.FrobeniusDescentExact.reconstruct-vector`. Proved here by Hilbert 90
-- (matrix form) rather than assumed.
-- Reference: J.-P. Serre, Local Fields, Ch. X §1, Prop. 3 and Ch. X §1 Hilbert 90 for GLₙ.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentCocycleExact {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) (n : ℕ) where

open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; Σ; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot; _≐_)
open CommutativeRing Field using (0#; _*_) renaming (Carrier to K)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
open import Matrix.Determinant Field using (det)
import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul as C
open import LinearAlgebra.FiniteTrace isField inverse σ σ0 σ1 add mul f using (Minimal; search)
import LinearAlgebra.OrbitBasis isField inverse nontrivial σ σ0 σ1 add mul f as O
open import LinearAlgebra.FrobeniusDescentCocycle isField inverse nontrivial σ σ0 σ1 add mul f n using (applyA; iterateF; trow)
import LinearAlgebra.FrobeniusDescentBasis isField inverse nontrivial σ σ0 σ1 add mul f n as B
import LinearAlgebra.FrobeniusDescentReconstruct isField inverse nontrivial σ σ0 σ1 add mul f n as R

module _ (cycle : ∀ x → C.pow (suc f) x ≡ x) (minimal : Minimal) where
  open O.Periodic.ExactOrder cycle (search minimal) using (basis; dual; reconstruct)
  open import LinearAlgebra.TraceDual isField σ σ0 σ1 add mul f using (Tr)

  -- Σⱼ bⱼ·Σₜ σᵗ(cⱼ·x) = x.
  dual-orbit : ∀ x → dot basis (λ j → sum {suc f} (λ t → C.pow (toℕ t) (dual j * x))) ≡ x
  dual-orbit x = trans (sum-cong-≋ (λ j → cong (basis j *_) (C.orbit-sum (suc f) (dual j * x)))) (reconstruct x)

  Result : Matrix n n → Set
  Result A = Σ (Matrix n n) λ Cm → det Cm ≢ 0# × (∀ (v : Row n) k → v k ≡ dot basis (λ j → trow A (suc f) (λ i → dual j * v i) k))

  finish : (A : Matrix n n) → (period : ∀ x → iterateF A (suc f) x ≐ x) → B.FixedBasis cycle (search minimal) A period → Result A
  finish A period (Cm , nz , fixedC) = Cm , nz , R.reconstruct-cocycle A Cm (λ m k → fixedC m k) basis dual dual-orbit nz

  descent : (A : Matrix n n) → (∀ x → iterateF A (suc f) x ≐ x) → Result A
  descent A period = finish A period (B.fixed-basis cycle (search minimal) A period)
