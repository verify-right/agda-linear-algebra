{-# OPTIONS --safe --without-K #-}
-- Weak kernels over a finite field Fin q (`LinearAlgebra.KernelBasis`): the left kernel of M is the transpose of the
-- generator matrix of the right kernel of Mᵀ.  Any row V with V·M = 0 factors as L·Kr with L = V·Coordᵀ.
-- Gives `Freyd.Kernel.WeakKernel` for 𝔽_q, hence kernels of Freyd maps between presentations over 𝔽_q.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Freyd.FieldKernel {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; dot; module Solve)
import LinearAlgebra.KernelBasis isField inverse nontrivial as KB
open CommutativeRing Field using (_*_; *-comm)
open import Matrix.Base (CommutativeRing.semiring Field) using (Matrix; _·_; _≋_; sum-cong-≋)
open import Freyd.Kernel Field using (WeakKernel)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using ()

private
  tr : ∀ {m n} → Matrix m n → Matrix n m
  tr M j l = M l j

fieldWeakKernel : WeakKernel
fieldWeakKernel = record
  { ker = λ {m} {n} M → Solve.nullity (tr M) , (λ i l → KB.K (tr M) l i)
  ; ker-zero = λ {m} {n} M i j → trans (sum-cong-≋ {m} (λ l → *-comm _ _)) (KB.kernel-generators (tr M) j i)
  ; ker-fact = λ {m} {n} {p} M V VM →
      (λ i c → dot (KB.Coord (tr M) c) (V i)) ,
      (λ i j → trans (sum-cong-≋ {Solve.nullity (tr M)} (λ c → *-comm _ _))
        (KB.generators-span (tr M) (V i) (λ k → trans (sum-cong-≋ {m} (λ l → *-comm _ _)) (VM i k)) j))
  }
