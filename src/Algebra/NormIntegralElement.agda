{-# OPTIONS --safe --without-K #-}
-- Norm and trace of an integral element of a finite free algebra are integral.
--
-- Let φ : R → B be a homomorphism of commutative rings, A a finite free commutative B-algebra given by a `Table`,
-- and a ∈ A a root of a monic f ∈ R[X]. Then the matrix M a of multiplication by a is a root of f, because
-- a ↦ M a is a ring homomorphism (`M-+`, `M-mul`, `M-scalar`), so `Algebra.NormIntegral` gives:
--   * `charpoly-integral`: the coefficients of χ_a are integral over R;
--   * `norm-integral`, `trace-integral`: N(a) and Tr(a) are integral over R.
-- Lean: Mathlib `Algebra.isIntegral_norm`, `Algebra.isIntegral_trace` (Mathlib/RingTheory/Norm/Basic.lean,
--   Mathlib/RingTheory/Trace/Basic.lean), which use a splitting field.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.NormIntegralElement {a b ℓa ℓb} (R : CommutativeRing a ℓa) (B : CommutativeRing b ℓb)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing B) φ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup)
open import Data.List.Base as L using (List)
import Data.List.Properties as LP
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as Eq
import Matrix.Base
import Matrix.SquareRing
import Polynomial.Multivariate
import Polynomial.ListRing
import Reduction.MonicSemantics
open import Algebra.FiniteFree B
open import Algebra.FreeAlgebraNormProduct B using (algebraRing)
open import Algebra.FreeAlgebraTrace B using (scalar)
open import Algebra.FreeAlgebraNorm B using (M-scalar)
import Algebra.NormIntegralCharpoly B as NC
import Algebra.NormIntegral R B φ hom as NI
open import Algebra.IntegralElement R B φ hom using (Integral)
open import Algebra.IntegralClosure R B φ hom using (integral-resp)
private
  module B = CommutativeRing B
  module MB = Matrix.Base B.semiring

module _ {n : ℕ} (T : Table n) {m} (d : Vec (CommutativeRing.Carrier R) m) where
  private
    A = algebraRing T
    module A = CommutativeRing A
    𝔹 = Matrix.SquareRing.Mat B n
    F₀ = Reduction.MonicSemantics.monic R d
    σ = NC.σ (Polynomial.ListRing.polyRing B) (Polynomial.ListRing.const B) (Polynomial.Multivariate.const-hom B B)
      (Polynomial.ListRing.X B) {n}
    module HB = NC.Horner 𝔹

    M-0 : M T (λ _ → B.0#) MB.≋ MB.O
    M-0 k j = B.trans (MB.sum-cong-≋ {n} (λ i → B.zeroˡ _)) (MB.sum-zero n)

  -- f(x) = 0 for f = monic d, coefficients mapped to A by r ↦ φ(r)·1.
  module _ (x : El n) (root : A._≈_ (NC.Horner.horner A.ring (L.map (scalar T ∘ φ) F₀) x) A.0#) where

    -- f(M x) = 0.
    matrix-root : HB.horner (L.map σ (L.map φ F₀)) (M T x) MB.≋ MB.O
    matrix-root = Eq.subst (λ l → HB.horner l (M T x) MB.≋ MB.O) (LP.map-∘ F₀) (Ring.trans 𝔹
      (HB.horner-cong (σ ∘ φ) (M T ∘ (scalar T ∘ φ)) (λ r → Ring.sym 𝔹 (M-scalar T (φ r))) (Ring.refl 𝔹) F₀)
      (Ring.trans 𝔹 (NC.horner-hom A.ring 𝔹 (M T) (M-+ T) (M-mul T) M-0 (scalar T ∘ φ) x F₀)
      (Ring.trans 𝔹 (M-cong T root) M-0)))
      where open import Algebra.Bundles using (Ring)

    charpoly-integral : Polynomial.ListRing._≈ₚ_ B (NI.χ (M T x))
      (Reduction.MonicSemantics.monic B (NI.c (M T x))) × (∀ i → Integral (lookup (NI.c (M T x)) i))
    charpoly-integral = NI.charpoly-integral (M T x) d matrix-root

    norm-integral : Integral (norm T x)
    norm-integral = NI.det-integral (M T x) d matrix-root

    trace-integral : Integral (trace T x)
    trace-integral = NI.trace-integral (M T x) d matrix-root
