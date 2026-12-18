{-# OPTIONS --safe --without-K #-}
-- Frobenius descent under an exact-order hypothesis, with the trace-dual pair constructed rather than assumed.
-- Hypotheses: σ is a ring endomorphism of 𝔽_q with σ^(f+1) = id (`period`) and, for each 0 < i ≤ f, some x with
-- σ^i x ≠ x (`minimal`, the exact-order condition; found by finite search in `LinearAlgebra.FiniteTrace`).
-- `LinearAlgebra.OrbitBasis.Periodic.ExactOrder` builds a basis b of size f+1 over the fixed field and its
-- trace dual c with ∑ⱼ bⱼ·Tr(cⱼ·x) = x (Artin independence of characters; see docs/FixedCoordinates.md).
-- `certificate` transports it to the trace of `LinearAlgebra.TwistedTrace`, discharging the `dual` hypothesis
-- of `LinearAlgebra.FrobeniusDescent`: every vector is a fixed-field combination of σ-fixed vectors
-- (`fixed`, `reconstruct-vector`).
--
-- Migrated from agda-tensor-geometry's Algebra.FrobeniusDescentExact (no change to the proofs, only to
-- the two migrated import paths LinearAlgebra.TwistedTrace / LinearAlgebra.FrobeniusDescent): every other
-- import it uses already lives in this library, so the module had no reason to live on the other side of
-- the repository boundary. See ATG-DESCENT-HANDOFF.md in agda-tensor-geometry for the coordination note.
-- Adapted from Codex's checked client ATG-linear-integration/TraceClient.agda.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentExact {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) where
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; dot)
open import Algebra.Bundles using (CommutativeRing)
import LinearAlgebra.TwistedTrace as TT
import LinearAlgebra.FrobeniusDescent as FD
open import LinearAlgebra.FiniteTrace isField inverse σ σ0 σ1 add mul f

import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul as C
import LinearAlgebra.OrbitBasis isField inverse nontrivial σ σ0 σ1 add mul f as O
private module T = TT (CommutativeRing.+-abelianGroup Field)
module Client (period : ∀ x → T.pow σ (cong σ) add σ0 (suc f) x ≡ x)
  (minimal : Minimal) where
  private
    agree : ∀ n x → T.pow σ (cong σ) add σ0 n x ≡ C.pow n x
    agree zero x = refl
    agree (suc n) x = cong σ (agree n x)

    cycle : ∀ x → C.pow (suc f) x ≡ x
    cycle x = trans (sym (agree (suc f) x)) (period x)

  open O.Periodic.ExactOrder cycle (search minimal) using (basis; dual; reconstruct)
  private module D = FD isField inverse
  certificate : ∀ x → dot basis (λ j → D.Tr σ add σ0 f period (dual j ⊗ x)) ≡ x
  certificate = transfer (T.tr σ (cong σ) add σ0) (λ x → refl) (λ n x → refl) basis dual reconstruct

  fixed = D.fixed σ add σ0 f period basis dual certificate
  reconstruct-vector = D.reconstruct σ add σ0 f period basis dual certificate
