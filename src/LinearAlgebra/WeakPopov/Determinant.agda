{-# OPTIONS --safe --without-K #-}
-- The degree of the determinant of a matrix in weak Popov form.
--
-- Let B be an n×n matrix over K[x] (K a field) whose rows are nonzero with
-- leading monomials (`Lead`, shift 0) in distinct columns π i, at degrees
-- ρᵢ. Then deg det B = Σᵢ ρᵢ (`det-degree`).
-- Proof: every entry of row i has degree ≤ ρᵢ, so the coefficient of x^{Σρ}
-- in det B is det L, where Lᵢⱼ is the coefficient of x^{ρᵢ} in Bᵢⱼ
-- (`Matrix.DeterminantTopCoefficient.det-top`), and higher coefficients
-- vanish (`det-below`). Ties of degree go to the rightmost column, so
-- Lᵢⱼ = 0 for j > π i and L i (π i) ≠ 0; hence det L ≠ 0
-- (`Matrix.PivotDeterminant.pivot-det`).
--
-- Reference: C. Hess, Computing Riemann–Roch spaces in algebraic function
--   fields and related topics, J. Symbolic Comput. 33 (2002) 425–445,
--   doi:10.1006/jsco.2001.0513, Lemma 4.1 (iv) (stated there for columns
--   and reduced bases; transpose for rows).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov.Determinant {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  {n : ℕ}
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above)
open import Algebra.Polynomial.DegreeBound isField using (Below; below; vanish)
open import Data.Fin.Base using (Fin; toℕ; _<_)
open import Data.Vec.Base using (tabulate)
open import Data.Nat.Base as ℕ using (suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import LinearAlgebra.WeakPopov.Lead isField _≟_ inverse {n} 0 (λ _ → 0) using (Lead; pivot; largest; key-sdeg; sdeg)
import LinearAlgebra.FieldIntegral
open import Matrix.DeterminantTopCoefficient isField using (total; det-top; det-below; leading-matrix)
import Matrix.PivotDeterminant isField 1≢0 (LinearAlgebra.FieldIntegral.integral isField inverse) as PD
import Matrix.Determinant.Base polyRing as DP

private
  sdeg-id : ∀ j e → sdeg j e ≡ e
  sdeg-id j e = trans (ℕP.+-identityʳ _) (ℕP.*-identityˡ e)

module _ (B : Fin n → Fin n → Poly) (π : Fin n → Fin n) (ρ : Fin n → ℕ)
  (lead : ∀ i → Lead (B i) (π i) (ρ i)) (distinct : ∀ {i j} → π i ≡ π j → i ≡ j) where

  private
    bounded : ∀ i j → Below (B i j) (suc (ρ i))
    bounded i j = below λ k le → go k le
      where
      go : ∀ k → suc (ρ i) ≤ k → coeff (B i j) k ≡ 0#
      go k le with coeff (B i j) k ≟ 0#
      ... | yes z = z
      ... | no nz = ⊥-elim (ℕP.<⇒≱ le (subst₂′ (key-sdeg (largest (lead i) j k nz))))
        where
        subst₂′ : sdeg j k ≤ sdeg (π i) (ρ i) → k ≤ ρ i
        subst₂′ h = subst (k ≤_) (sdeg-id (π i) (ρ i)) (subst (_≤ sdeg (π i) (ρ i)) (sdeg-id j k) h)

    right : ∀ i j → π i < j → leading-matrix B ρ bounded i j ≡ 0#
    right i j lt with coeff (B i j) (ρ i) ≟ 0#
    ... | yes z = z
    ... | no nz = ⊥-elim (ℕP.<⇒≱ lt (ℕP.+-cancelʳ-≤ _ (toℕ j) (toℕ (π i)) (largest (lead i) j (ρ i) nz)))

  -- deg det B = Σᵢ ρᵢ.
  det-degree : Degree (DP.det B) (total (tabulate ρ))
  det-degree = degree-at
    (λ z → PD.pivot-det (leading-matrix B ρ bounded) π distinct (λ i → leading (pivot (lead i))) right
      (trans (sym (det-top B ρ bounded)) z))
    (λ k lt → vanish (det-below B ρ bounded) k lt)
