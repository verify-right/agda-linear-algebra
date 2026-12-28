{-# OPTIONS --safe --without-K #-}
-- The Hankel matrix of a sequence μ with μ n = 0 for n < m and μ m = 1, on Fin (m + 1):  H e f = μ (e + f).
-- Reversing the columns (R e f = I e (opposite f), an involutive permutation matrix) gives the unit lower-triangular matrix
-- K = H·R,  K e f = μ (e + m − f).  Results, for the data of `LinearAlgebra.TensorDuality`:
--   `K≋HR`, `K-triangular`, `K-diagonal` (diagonal blocks injective), `R-sparse` (R e f = 0 unless e + f = m),
--   `KG` (a right inverse G of K, from `LinearAlgebra.UnitTriangularInverse`: triangular with unit diagonal).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.HankelAntiTriangular {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; zeroˡ; zeroʳ; *-identityˡ; *-comm)
  renaming (*-cong to *-cong)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityʳ)
open import Matrix.Selection semiring using (colsAt; select-cols)
open import Algebra.FinSumSupport (CommutativeRing.+-monoid R) using (sum-zeros; sum-single)
open import Matrix.IdentityBlocks semiring using (I-same; I-off)
open import LinearAlgebra.UnitTriangularInverse R using (lower-inverse)
open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq)
open import Finite.BoundedSumFin R using (sumN-fin)
open import Polynomial.BoundedSum R using (sumN)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; opposite)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡

I-kron : ∀ {n} (j e : Fin n) → I j e ≈ kron (toℕ j) (toℕ e)
I-kron j e with j FP.≟ e
... | yes ≡.refl = trans (I-same j) (sym (kron-refl (toℕ j)))
... | no ne = trans (I-off j e ne) (sym (kron-neq (toℕ j) (toℕ e) (λ eq → ne (FP.toℕ-injective eq))))

module _ (m : ℕ) (μ : ℕ → Carrier) (μ0 : ∀ n → n < m → μ n ≈ 0#) (μ1 : μ m ≈ 1#) where

  D = suc m

  H : Matrix D D
  H e f = μ (toℕ e ℕ.+ toℕ f)

  Rv : Matrix D D
  Rv = colsAt opposite

  K : Matrix D D
  K e f = H e (opposite f)

  K≋HR : K ≋ H · Rv
  K≋HR e f = sym (select-cols H opposite e f)

  e+opp : ∀ f → toℕ f ℕ.+ toℕ (opposite f) ≡.≡ m
  e+opp f = ≡.trans (≡.cong (toℕ f ℕ.+_) (FP.opposite-prop f)) (NP.m+[n∸m]≡n (NP.≤-pred (FP.toℕ<n f)))

  R-sparse : ∀ e f → toℕ e ℕ.+ toℕ f ≡.≢ m → Rv e f ≈ 0#
  R-sparse e f ne = I-off e (opposite f) (λ eq → ne (≡.trans (≡.cong (ℕ._+ toℕ f) (≡.cong toℕ eq)) (≡.trans (NP.+-comm (toℕ (opposite f)) (toℕ f)) (e+opp f))))

  K-triangular : Triangular K toℕ
  K-triangular e f lt = μ0 _ (≡.subst (toℕ e ℕ.+ toℕ (opposite f) <_) (e+opp f) (NP.+-monoˡ-< (toℕ (opposite f)) lt))

  K-diag-entry : ∀ q → K q q ≈ 1#
  K-diag-entry q = trans (CommutativeRing.reflexive R (≡.cong μ (e+opp q))) μ1

  K-diagonal : ∀ L → DiagonalInjective K toℕ L
  K-diagonal L w off rows q with toℕ q NP.≟ L
  ... | no ne = off q ne
  ... | yes eq = trans (sym (*-identityˡ _)) (trans (*-cong (sym (K-diag-entry q)) refl)
      (trans (sym (sum-single (λ q′ → K q q′ * w q′) q (λ q′ ne′ → trans (*-cong refl (off q′ (λ eq′ → ne′ (FP.toℕ-injective (≡.trans eq′ (≡.sym eq)))))) (zeroʳ _)))) (rows q eq)))

  -- Right inverse of K: lower-triangular with unit diagonal (`LinearAlgebra.UnitTriangularInverse`).
  K-inverse : Σ (Matrix D D) (λ G → K · G ≋ I)
  K-inverse = lower-inverse K (λ e f lt → K-triangular e f lt) (λ q → 1# , trans (*-cong (K-diag-entry q) refl) (*-identityˡ _))

  G : Matrix D D
  G = proj₁ K-inverse

  KG : K · G ≋ I
  KG = proj₂ K-inverse
