{-# OPTIONS --safe --without-K #-}
-- det A = ± ∏ᵢ dᵢ for the Smith diagonal (dᵢ) of an integer matrix.
--
-- From the certificate U A V = D with integral inverses of U and V:
--   * det U · det U⁻¹ = det I = 1, so det U = ±1 (and likewise det V),
--   * det D = ∏ᵢ dᵢ since D is diagonal (`Matrix.Determinant.Triangular.upper`),
--   * det U · det A · det V = det D by multiplicativity (`Matrix.Determinant.det-mul`).
-- References: Newman, Integral Matrices, Ch. II; multiplicativity and triangular determinants are
-- `Matrix.Determinant` in agda-math (Lang, Algebra, XIII §4).
module Arithmetic.SmithDeterminant where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible; inverse; left; Equivalent)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; det-identity; det-cong; ∏)
open import Matrix.Determinant.Triangular ZP.+-*-commutativeRing using (upper; prod; prod-cong)
open import Integer.Smith using (Result; smith)
open import Arithmetic.SmithResidue using (diagonal)

-- x · y = 1 in ℤ forces x = ±1.
unit : ∀ x y → x ℤ.* y ≡ + 1 → x ≡ + 1 ⊎ x ≡ - (+ 1)
unit x y h = go x (NP.m*n≡1⇒m≡1 ℤ.∣ x ∣ ℤ.∣ y ∣ (E.trans (sym (ZP.abs-* x y)) (cong ℤ.∣_∣ h)))
  where
  go : ∀ x → ℤ.∣ x ∣ ≡ 1 → x ≡ + 1 ⊎ x ≡ - (+ 1)
  go (+ .1) refl = inj₁ refl
  go -[1+ .0 ] refl = inj₂ refl

-- An invertible integer matrix has determinant ±1.
det-unit : ∀ {n} {U : Matrix n n} (I′ : Invertible U) → det U ≡ + 1 ⊎ det U ≡ - (+ 1)
det-unit {n} {U} I′ = unit (det U) (det (inverse I′))
  (trans (ZP.*-comm (det U) (det (inverse I′)))
    (trans (sym (det-mul (inverse I′) U)) (trans (det-cong {n} (left I′)) (det-identity n))))

-- Smith diagonal of A.
diag : ∀ {n} (A : Matrix n n) → Fin n → ℤ
diag A i = Result.D (smith A) i i

-- ε₁ · x · ε₂ = P with ε₁, ε₂ = ±1 gives x = ±P.
sign-case : ∀ e₁ e₂ x P → e₁ ≡ + 1 ⊎ e₁ ≡ - (+ 1) → e₂ ≡ + 1 ⊎ e₂ ≡ - (+ 1) →
  e₁ ℤ.* x ℤ.* e₂ ≡ P → x ≡ P ⊎ x ≡ - P
sign-case e₁ e₂ x P (inj₁ refl) (inj₁ refl) h = inj₁ (trans (sym (c11 x)) h)
  where c11 : ∀ x → (+ 1) ℤ.* x ℤ.* (+ 1) ≡ x
        c11 = solve-∀
sign-case e₁ e₂ x P (inj₁ refl) (inj₂ refl) h = inj₂ (trans (c12 x) (cong -_ h))
  where c12 : ∀ x → x ≡ - ((+ 1) ℤ.* x ℤ.* (- (+ 1)))
        c12 = solve-∀
sign-case e₁ e₂ x P (inj₂ refl) (inj₁ refl) h = inj₂ (trans (c21 x) (cong -_ h))
  where c21 : ∀ x → x ≡ - ((- (+ 1)) ℤ.* x ℤ.* (+ 1))
        c21 = solve-∀
sign-case e₁ e₂ x P (inj₂ refl) (inj₂ refl) h = inj₁ (trans (sym (c22 x)) h)
  where c22 : ∀ x → (- (+ 1)) ℤ.* x ℤ.* (- (+ 1)) ≡ x
        c22 = solve-∀

-- det A = ± ∏ dᵢ.
det-smith : ∀ {n} (A : Matrix n n) → det A ≡ ∏ (diag A) ⊎ det A ≡ - ∏ (diag A)
det-smith {n} A = sign-case (det U) (det V) (det A) (∏ (diag A)) (det-unit LI) (det-unit RI) eq
  where
  r = smith A
  module E′ = Equivalent (Result.equivalent r)
  LI = E′.left-invertible
  RI = E′.right-invertible
  U = E′.left-factor
  V = E′.right-factor
  Dm = Result.D r

  prod≡∏ : ∀ {k} (f : Fin k → ℤ) → prod f ≡ ∏ f
  prod≡∏ {ℕ.zero} f = refl
  prod≡∏ {ℕ.suc k} f = cong (λ z → f Data.Fin.Base.zero ℤ.* z) (prod≡∏ (λ i → f (Data.Fin.Base.suc i)))

  det-D : det Dm ≡ ∏ (diag A)
  det-D = trans (upper Dm (λ i j lt → diagonal (Result.normal r) i j (λ e → NP.<⇒≢ lt (sym e)))) (prod≡∏ (diag A))

  -- det U · det A · det V = ∏ dᵢ
  eq : det U ℤ.* det A ℤ.* det V ≡ ∏ (diag A)
  eq = trans (sym (trans (det-mul (U · A) V) (cong (λ z → z ℤ.* det V) (det-mul U A)))) (trans (det-cong {n} E′.certificate) det-D)
