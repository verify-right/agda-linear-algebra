{-# OPTIONS --safe --without-K #-}
-- The degree of the determinant of a matrix in shifted weak Popov form.
--
-- Fix column shifts s and weight W = 1. Let B ∈ K[x]^{n×n} have nonzero
-- rows whose s-leading monomials lie in distinct columns π i, at degrees
-- eᵢ, so that row i has shifted degree ρᵢ = eᵢ + s_{π i}. Then
--   deg det B + Σⱼ sⱼ = Σᵢ ρᵢ                              (`shifted-det-degree`).
-- Proof: multiplying column j by x^{sⱼ} turns s-leading monomials into
-- 0-leading monomials at degree eᵢ + s_{π i} (`lead-shift`), so
-- `LinearAlgebra.WeakPopov.Determinant.det-degree` applies to B·diag(x^{sⱼ}),
-- whose determinant is det B·x^{Σ sⱼ} (`Matrix.Determinant.det-column-scale`).
--
-- Reference: C. Hess, Computing Riemann–Roch spaces in algebraic function
--   fields and related topics, J. Symbolic Comput. 33 (2002) 425–445,
--   doi:10.1006/jsco.2001.0513, Lemma 4.1 (iv); T. Mulders and
--   A. Storjohann, J. Symbolic Comput. 35 (2003) 377–401, §2 (shifts).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov.ShiftedDeterminant {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  {n : ℕ} (s : Fin n → ℕ)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; shift; view; zero-poly; degree; degree-nonzero; degree-unique; degree-cong; module Domain)
open import Data.Nat.Base as ℕ using (zero; suc; _+_; _*_; _≤_; _<_; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (toℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Base using (tabulate)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
import LinearAlgebra.FieldIntegral
open Domain (LinearAlgebra.FieldIntegral.integral isField inverse) using (degree-*)
import LinearAlgebra.WeakPopov.Lead isField _≟_ inverse {n} 0 s as LS
import LinearAlgebra.WeakPopov.Lead isField _≟_ inverse {n} 0 (λ _ → 0) as L0
open import LinearAlgebra.WeakPopov.Determinant isField _≟_ inverse 1≢0 {n} using (det-degree)
open import Matrix.DeterminantTopCoefficient isField using (total)
open import Algebra.Bundles using (CommutativeRing)
module PR = CommutativeRing polyRing
open import Matrix.Determinant polyRing using (det; det-cong; det-column-scale; ∏)

------------------------------------------------------------------------
-- Multiplication by x^k.

shiftBy : ℕ → Poly → Poly
shiftBy zero p = p
shiftBy (suc k) p = 0# ∷ shiftBy k p

xpow : ℕ → Poly
xpow k = shiftBy k (const 1#)

coeff-low : ∀ k p i → i < k → coeff (shiftBy k p) i ≡ 0#
coeff-low (suc k) p zero _ = refl
coeff-low (suc k) p (suc i) (ℕ.s≤s lt) = coeff-low k p i lt

coeff-high : ∀ k p i → coeff (shiftBy k p) (k + i) ≡ coeff p i
coeff-high zero p i = refl
coeff-high (suc k) p i = coeff-high k p i

degree-shiftBy : ∀ k {p d} → Degree p d → Degree (shiftBy k p) (k + d)
degree-shiftBy zero D = D
degree-shiftBy (suc k) D = shift (degree-shiftBy k D)

shiftBy-* : ∀ k p → shiftBy k p ≈ₚ p *ₚ xpow k
shiftBy-* zero p = ≈-sym (*-identityʳ p)
shiftBy-* (suc k) p = ≈-trans (cons-cong refl (shiftBy-* k p)) (≈-sym (*-shift p (xpow k)))

shiftBy-+ : ∀ a b p → shiftBy a (shiftBy b p) ≡ shiftBy (a + b) p
shiftBy-+ zero b p = refl
shiftBy-+ (suc a) b p = cong (0# ∷_) (shiftBy-+ a b p)

xpow-* : ∀ a b → xpow a *ₚ xpow b ≈ₚ xpow (b + a)
xpow-* a b = ≈-trans (≈-sym (shiftBy-* b (xpow a))) (≈-reflexive′ (shiftBy-+ b a (const 1#)))
  where
  ≈-reflexive′ : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≈-reflexive′ refl = ≈-refl

∏-xpow : ∀ {m} (t : Fin m → ℕ) → ∏ (λ j → xpow (t j)) ≈ₚ xpow (total (tabulate t))
∏-xpow {zero} t = ≈-refl
∏-xpow {suc m} t = ≈-trans (*-congʳ (xpow (t fzero)) (∏-xpow (λ j → t (fsuc j))))
  (≈-trans (xpow-* (t fzero) _) (≈-reflexive′ (cong xpow (ℕP.+-comm (total (tabulate (λ j → t (fsuc j)))) (t fzero)))))
  where
  ≈-reflexive′ : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≈-reflexive′ refl = ≈-refl

------------------------------------------------------------------------
-- s-leading monomials become 0-leading monomials.

private
  one* : ∀ x → 1 * x ≡ x
  one* = ℕP.*-identityˡ

  sdeg0 : ∀ x → 1 * x + 0 ≡ x
  sdeg0 x = trans (ℕP.+-identityʳ _) (one* x)

lead-shift : ∀ {v j e} → LS.Lead v j e → L0.Lead (λ k → shiftBy (s k) (v k)) j (s j + e)
lead-shift {v} {j} {e} L = L0.lead-at (degree-shiftBy (s j) (LS.pivot L)) top
  where
  goal : ℕ
  goal = toℕ j + (1 * (s j + e) + 0) * n
  top : ∀ k e″ → coeff (shiftBy (s k) (v k)) e″ ≢ 0# → L0.key k e″ ≤ goal
  top k e″ nz with s k ℕP.≤? e″
  ... | no gt = ⊥-elim (nz (coeff-low (s k) (v k) e″ (ℕP.≰⇒> gt)))
  ... | yes le = subst₂ _≤_
      (cong (λ x → toℕ k + x * n) (trans (trans (cong (_+ s k) (one* i)) (ℕP.+-comm i (s k))) (trans (ℕP.m+[n∸m]≡n le) (sym (sdeg0 e″)))))
      (cong (λ x → toℕ j + x * n) (trans (cong (_+ s j) (one* e)) (trans (ℕP.+-comm e (s j)) (sym (sdeg0 (s j + e))))))
      (LS.largest L k i nz′)
    where
    i : ℕ
    i = e″ ∸ s k
    nz′ : coeff (v k) i ≢ 0#
    nz′ z = nz (trans (cong (coeff (shiftBy (s k) (v k))) (sym (ℕP.m+[n∸m]≡n le))) (trans (coeff-high (s k) (v k) i) z))

------------------------------------------------------------------------
-- The determinant.

module _ (B : Fin n → Fin n → Poly) (π : Fin n → Fin n) (e : Fin n → ℕ)
  (lead : ∀ i → LS.Lead (B i) (π i) (e i)) (distinct : ∀ {i j} → π i ≡ π j → i ≡ j) where

  -- The shifted degree of row i.
  ρ : Fin n → ℕ
  ρ i = s (π i) + e i

  private
    B′ : Fin n → Fin n → Poly
    B′ i k = shiftBy (s k) (B i k)

    scaled : det B′ ≈ₚ det B *ₚ xpow (total (tabulate s))
    scaled = ≈-trans (det-cong (λ i k → shiftBy-* (s k) (B i k)))
      (≈-trans (det-column-scale (λ k → xpow (s k)) B) (*-congʳ (det B) (∏-xpow s)))

    D′ : Degree (det B′) (total (tabulate ρ))
    D′ = det-degree B′ π ρ (λ i → lead-shift (lead i)) distinct

    xpow-degree : ∀ k → Degree (xpow k) k
    xpow-degree k = subst (Degree (xpow k)) (ℕP.+-identityʳ k)
      (degree-shiftBy k (degree-at 1≢0 λ { (suc m) _ → refl }))

  -- deg det B + Σⱼ sⱼ = Σᵢ ρᵢ.
  shifted-det-degree : Σ ℕ λ d → Degree (det B) d × d + total (tabulate s) ≡ total (tabulate ρ)
  shifted-det-degree with view (det B)
  ... | zero-poly z = ⊥-elim (degree-nonzero D′ (≈-trans scaled (zero-* (xpow _) z)))
  ... | degree d D _ = d , D , degree-unique (degree-cong (≈-sym scaled) (degree-* D (xpow-degree _))) D′
