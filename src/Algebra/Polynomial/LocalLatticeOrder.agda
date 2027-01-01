{-# OPTIONS --safe --without-K #-}
-- The dimension of O^n / T·O^n is ord_t det T.
--
-- For T ∈ K[t]^{n×n} with det T ≠ 0, `local-lattice-index` (`Algebra.Polynomial.LocalLatticeIndex`) gives
-- O^n / T·O^n ≅ K^k with k = k₀ + ⋯ + k_{n−1} and Smith pivots dᵢ = t^{kᵢ}·uᵢ, uᵢ(0) ≠ 0. `det-order`:
-- k = v_t(det T), the t-adic valuation (`Algebra.UniformizerValuation.valuation` for the uniformizer t,
-- `Algebra.UniformizerValuationPolynomial.X-uniformizer`). So dim_K O^n / T·O^n = ord_t det T.
-- Proof: v_t(det T) = Σ v_t(dᵢ) (`Algebra.SmithDeterminantValuation.det-valuation`), and v_t(dᵢ) = kᵢ by uniqueness
-- of the exponent (`valuation-split`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7; J.-P. Serre, Local Fields, GTM 67, Ch. I §1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.LocalLatticeOrder {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; _·_; ·-cong)
open import Algebra.Polynomial.LocalAtZero isField _≟_ inverse 1≢0 using (Regular)
open import Algebra.Polynomial.Degree isField _≟_ using (Zero)
open import Algebra.Polynomial.LocalLatticeIndex isField _≟_ inverse 1≢0 using (exponent; pivot-split; module DC)
open import Algebra.PolynomialEuclidean isField _≟_ inverse 1≢0 using (euclidean; measure; smith; Result)
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (X-uniformizer; dvd⇒hd)
open import Algebra.UniformizerValuation polyRing using (valuation; factorize; exponent-unique; πpow; module Factorization)
open import Algebra.SmithDeterminantValuation polyRing euclidean measure using (det-valuation; det-nz; det-pivots-nz)
open import Algebra.SmithLocalExponents polyRing using (vsum)
open import Algebra.SmithDivisors polyRing using (factor)
open import Polynomial.ListTaylor Ring using (pow)
open import Matrix.Determinant polyRing using (det)
import Matrix.Base
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P

private
  U = X-uniformizer
  module MP = Matrix.Base (CommutativeRing.semiring polyRing)

-- The valuation does not depend on the proof that x ≠ 0.
valuation-irrelevant : ∀ x (a b : ¬ Zero x) → valuation U x a ≡ valuation U x b
valuation-irrelevant x a b = exponent-unique U (coprime Fa) (coprime Fb) (≈-trans (≈-sym (equation Fa)) (equation Fb))
  where
  open Factorization
  Fa = factorize U x a
  Fb = factorize U x b

-- The power t^e of `Polynomial.ListTaylor` is the power of the uniformizer.
pow-πpow : ∀ e → pow X e ≈ₚ πpow U e
pow-πpow zero = ≈-refl
pow-πpow (suc e) = *-cong (≈-refl {X}) (pow-πpow e)

-- v_t(t^e·u) = e when u(0) ≠ 0.
valuation-split : ∀ {x e u} (nz : ¬ Zero x) → x ≈ₚ pow X e *ₚ u → Regular u → valuation U x nz ≡ e
valuation-split {x} {e} {u} nz x≈ ru = exponent-unique U (coprime F) (λ d → ru (dvd⇒hd d)) (≈-trans (≈-sym (equation F)) (≈-trans x≈ (*-cong (pow-πpow e) (≈-refl {u}))))
  where
  open Factorization
  F = factorize U x nz

-- Σ of valuations as a sum over Fin n.
vsum-total : ∀ k (g : ℕ → Poly) nz (e : Fin k → ℕ) → (∀ i (a : ¬ Zero (g (toℕ i))) → valuation U (g (toℕ i)) a ≡ e i) →
  vsum U g k nz ≡ DC.total e
vsum-total zero g nz e h = P.refl
vsum-total (suc k) g nz e h = P.cong₂ ℕ._+_ (h Fin.zero (nz 0 (s≤s z≤n)))
  (vsum-total k (λ i → g (suc i)) (λ i lt → nz (suc i) (s≤s lt)) (λ i → e (Fin.suc i)) (λ i → h (Fin.suc i)))

-- dim_K O^n / T·O^n = k₀ + ⋯ + k_{n−1} = v_t(det T).
det-order : ∀ {n} (T : MP.Matrix n n) (nz : ¬ Zero (det T)) → valuation U (det T) nz ≡ DC.total (exponent T nz)
det-order {n} T nz = P.trans (valuation-irrelevant (det T) nz (det-nz U r nzs))
  (P.trans (det-valuation U r nzs) (vsum-total n (factor s) nzs (exponent T nz)
    (λ i a → valuation-split a (proj₂ (proj₂ (pivot-split T nz i))) (proj₁ (proj₂ (pivot-split T nz i))))))
  where
  r = smith T
  s = Result.normal r
  nzs = det-pivots-nz r nz
