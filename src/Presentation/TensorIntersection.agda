{-# OPTIONS --safe --without-K #-}
-- Tensor intersection over a finite field: ker [R ⊗ 1 ; 1 ⊗ S] = ker R ⊗ ker S.
--
-- Write z ∈ Fⁿ ⊗ Fᵖ as an n × p matrix C. Then (R ⊗ 1) z = 0 is R C = 0 and (1 ⊗ S) z = 0 is C Sᵀ = 0 (`Constrained`).
-- With kernel bases K, L of R, S and their left inverses P, Q (`LinearAlgebra.KernelBasis`), every constrained C is
-- C = K c Lᵀ for the unique coefficient matrix c = P C Qᵀ (`existence`, `uniqueness`), and every K c Lᵀ is constrained
-- (`preservation`). All dimensions may be zero (empty subsets, zero-row constraints).
-- This is a restatement of `LinearAlgebra.TensorKernel` (agda-linear-algebra, Codex) with A = R and B = Sᵀ; its
-- flattened form ker [I ⊗ A ; Bᵀ ⊗ I] is `LinearAlgebra.TensorKernelNullity`. No new proof is given here.
-- Reference: R. A. Horn, C. R. Johnson, Topics in Matrix Analysis, Cambridge University Press, 1991, Chapter 4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.TensorIntersection {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ)
import LinearAlgebra.TensorKernel isField inverse nontrivial as TK
open TK using (_≈_; ≈-trans; ≈-sym; ∙-congˡ; ∙-congʳ)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (Coord)

private
  0# = 𝟘

module _ {r s n p} (R : Matrix r n) (S : Matrix s p) where
  νR = Solve.nullity R
  νS = Solve.nullity S

  Constrained : Matrix n p → Set
  Constrained C = (∀ i j → (R ∙ C) i j ≡ 0#) × (∀ i j → (C ∙ (S ᵀ)) i j ≡ 0#)

  -- z = (K ⊗ L) c and c = (P ⊗ Q) z.
  embed : Matrix (Solve.nullity R) (Solve.nullity ((S ᵀ) ᵀ)) → Matrix n p
  embed = TK.encode R (S ᵀ)
  coefficients : Matrix n p → Matrix (Solve.nullity R) (Solve.nullity ((S ᵀ) ᵀ))
  coefficients = TK.decode R (S ᵀ)

  preservation : ∀ c → Constrained (embed c)
  preservation c = TK.encode-left R (S ᵀ) c , TK.encode-right R (S ᵀ) c

  existence : ∀ C → Constrained C → embed (coefficients C) ≈ C
  existence C (l , r′) = TK.encode-decode R (S ᵀ) C l r′

  coefficients-embed : ∀ c → coefficients (embed c) ≈ c
  coefficients-embed = TK.decode-encode R (S ᵀ)

  coefficients-cong : ∀ {C D} → C ≈ D → coefficients C ≈ coefficients D
  coefficients-cong e = ∙-congˡ (Coord ((S ᵀ) ᵀ) ᵀ) (∙-congʳ (Coord R) e)

  uniqueness : ∀ c c′ → embed c ≈ embed c′ → c ≈ c′
  uniqueness c c′ e = ≈-trans (≈-sym (coefficients-embed c)) (≈-trans (coefficients-cong e) (coefficients-embed c′))
