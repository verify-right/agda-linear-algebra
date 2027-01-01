{-# OPTIONS --safe --without-K #-}
-- ℓ(D) = Σ max(0, dᵢ + 1) from a simultaneous basis.
--
-- Let u₀, …, u_{n−1} be a basis with U = ⊕ K[x]·uᵢ and V = ⊕ R∞·x^{dᵢ}uᵢ (Hess, Cor. 4.3–4.4). Then an element
-- of U is Σ cᵢuᵢ with cᵢ ∈ K[x], and it lies in V exactly when deg cᵢ ≤ dᵢ for every i. The record
-- `SimultaneousBasis` states this description of L(D) = U ∩ V as an interface: a K-linear injective map
-- `coords` from L(D) to K[x]^n whose image is the tuples with deg cᵢ ≤ dᵢ, written Lt (width dᵢ) cᵢ
-- (all coefficients from width dᵢ = max(0, dᵢ+1) on vanish). The interface is not derived here.
-- `dimension`: L(D) ≅ K^{Σ width dᵢ}, so ℓ(D) = Σ max(0, dᵢ + 1).
-- Proof: polynomials of degree < m are representatives of K[x]/(x^m) (`bounded-mod`, and the remainder of
-- `Reduction.PowerRemainder`), so the coordinates of ⊕ K[x]/(x^{width dᵢ})
-- (`Algebra.Polynomial.DiagonalQuotientCoordinates.columns`) are coordinates on L(D).
-- Reference: F. Hess, Computing Riemann–Roch spaces in algebraic function fields and related
--   topics, J. Symbolic Comput. 33 (2002) 425–445, doi:10.1006/jsco.2001.0513, Cor. 4.3–4.4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.BoundedDimension {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Bundles using (CommutativeRing)
open import Polynomial.ListRing Ring using (X-shift)
open import Polynomial.ListTaylor Ring using (pow)
open import Polynomial.MixedRadixBasis Ring using (Monic; Monic-Xpow; Monic-X; Monic-one; Monic-cong; Monic-deg)
open import Polynomial.UnitNodeVanishing Ring using (Lt; coeff-length)
open import Reduction.PowerRemainder Ring using (remainder; quotient; power-ideal; power-bounded)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.List.Base using ([]; length)
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base (CommutativeRing.semiring polyRing) using (_≋_; O)
open import Matrix.QuotientRelation polyRing using (Col; _⊞_)
import Algebra.CoordinateSystem
import Algebra.Polynomial.QuotientCoordinates
import Algebra.Polynomial.DiagonalQuotientCoordinates
open import Ring.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_; :-_)

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  zero? = λ (a : A) → a ≟ 0#
  module QC = Algebra.Polynomial.QuotientCoordinates Ring zero? inverse 1≢0
  module DQ = Algebra.Polynomial.DiagonalQuotientCoordinates Ring zero? inverse 1≢0

-- max(0, d + 1).
width : ℤ → ℕ
width d = ℤ.∣ (d ℤ.+ + 1) ℤ.⊔ + 0 ∣

------------------------------------------------------------------------
-- Polynomials of degree < m represent K[x]/(x^m).

private
  coeff-Xpow : ∀ m z j → coeff (pow X m *ₚ z) (m ℕ.+ j) ≡ coeff z j
  coeff-Xpow zero z j = at (PR.*-identityˡ z) j
  coeff-Xpow (suc m) z j = P.trans (at (≈-trans (PR.*-assoc X (pow X m) z) (X-shift (pow X m *ₚ z))) (suc m ℕ.+ j)) (coeff-Xpow m z j)

bounded-mod : ∀ m {p q} → Lt m p → Lt m q → QC.Mod (pow X m) p q → p ≈ₚ q
bounded-mod m {p} {q} lp lq (z , e) = ≈-trans e (≈-trans (+-cong (≈-refl {q}) (≈-trans (*-cong (≈-refl {pow X m}) z≈) (PR.zeroʳ (pow X m))))
  (PR.+-identityʳ q))
  where
  cz : ∀ j → coeff z j ≡ 0#
  cz j = P.trans (P.sym (coeff-Xpow m z j)) (P.trans (P.sym (F.+-identityˡ _))
    (P.trans (P.cong (F._+ coeff (pow X m *ₚ z) (m ℕ.+ j)) (P.sym (lq (m ℕ.+ j) (NP.m≤m+n m j))))
      (P.trans (P.sym (coeff-+ q (pow X m *ₚ z) (m ℕ.+ j))) (P.trans (P.sym (at e (m ℕ.+ j))) (lp (m ℕ.+ j) (NP.m≤m+n m j))))))
  z≈ : z ≈ₚ []
  z≈ = coeffs cz

private
  monicX : Monic 1 X
  monicX = Monic-cong {p = X *ₚ const 1#} (PR.*-identityʳ X) (Monic-X Monic-one)

  monic : ∀ m → Monic m (pow X m)
  monic m = Monic-cong {p = pow X m *ₚ const 1#} (PR.*-identityʳ (pow X m))
    (Monic-deg {p = pow X m *ₚ const 1#} (NP.+-identityʳ m) (Monic-Xpow m Monic-one))

  -- The remainder of p modulo x^m has degree < m and is congruent to p.
  rem : ℕ → Poly → Poly
  rem m = remainder X monicX m

  rem-bounded : ∀ m p → Lt m (rem m p)
  rem-bounded m p i le = coeff-length (rem m p) i (P.subst (_≤ i) (P.sym (P.trans (power-bounded X monicX m p) (NP.*-identityʳ m))) le)

  rem-mod : ∀ m p → QC.Mod (pow X m) (rem m p) p
  rem-mod m p = -ₚ quotient X monicX m p , ≈-sym (≈-trans (+-cong (power-ideal X monicX m p) (≈-refl {pow X m *ₚ (-ₚ Q)}))
    (solve 3 (λ Q P r → (Q :* P :+ r) :+ P :* (:- Q) := r) PR.refl Q (pow X m) (rem m p)))
    where Q = quotient X monicX m p

------------------------------------------------------------------------
-- The interface: L(D) in the coordinates of a simultaneous basis.

record SimultaneousBasis (n : ℕ) (d : Fin n → ℤ) : Set₁ where
  field
    L : Set
    _≈L_ : Rel L _
    _+L_ : L → L → L
    0L : L
    _∙L_ : A → L → L
    0+0 : (0L +L 0L) ≈L 0L
    coords : L → Col n
    coords-cong : ∀ {x y} → x ≈L y → coords x ≋ coords y
    coords-+ : ∀ x y → coords (x +L y) ≋ (coords x ⊞ coords y)
    coords-∙ : ∀ a x → coords (a ∙L x) ≋ (a DQ.⋆ coords x)
    coords-injective : ∀ {x y} → coords x ≋ coords y → x ≈L y
    bounded : ∀ x i → Lt (width (d i)) (coords x i Fin.zero)
    complete : ∀ (c : Col n) → (∀ i → Lt (width (d i)) (c i Fin.zero)) → ∃ λ x → coords x ≋ c

module _ {n : ℕ} {d : Fin n → ℤ} (B : SimultaneousBasis n d) where
  open SimultaneousBasis B
  module CSL = Algebra.CoordinateSystem Ring zero? inverse 1≢0 {V = L} _≈L_ _+L_ 0L _∙L_ 0+0

  private
    m : Fin n → ℕ
    m i = width (d i)
    S = DQ.columns (λ i → pow X (m i)) m (λ i → QC.monic-quotient (pow X (m i)) (monic (m i)))
    module CSC = Algebra.CoordinateSystem Ring zero? inverse 1≢0 {V = Col n} _≋_ _⊞_ O DQ._⋆_ (λ i j → PR.+-identityˡ _)
    module C = CSC.Sys S

    -- Bounded tuples that agree modulo x^{mᵢ} are equal.
    diag-equal : ∀ x y → DQ.Diag (λ i → pow X (m i)) (coords x) (coords y) → coords x ≋ coords y
    diag-equal x y h i Fin.zero = bounded-mod (m i) (bounded x i) (bounded y i) (h i)

    -- Componentwise remainders.
    reduced : Col n → Col n
    reduced v i j = rem (m i) (v i j)

  -- L(D) ≅ K^{Σ max(0, dᵢ + 1)}.
  dimension : CSL.Sys _≈L_ (DQ.total m)
  dimension = record
    { coord = λ x → C.coord (coords x)
    ; rel-≋ = λ r → r
    ; iff⇒ = λ r → C.iff⇒ (C.rel-≋ (coords-cong r))
    ; iff⇐ = λ {x} {y} h → coords-injective (diag-equal x y (C.iff⇐ h))
    ; add = λ x y s → F.trans (C.iff⇒ (C.rel-≋ (coords-+ x y)) s) (C.add (coords x) (coords y) s)
    ; hom = λ x a s → F.trans (C.iff⇒ (C.rel-≋ (coords-∙ a x)) s) (C.hom (coords x) a s)
    ; onto = λ y → let v = proj₁ (C.onto y)
                       w = complete (reduced v) (λ i k le → rem-bounded (m i) (v i Fin.zero) k le)
                   in proj₁ w , λ s → F.trans (C.iff⇒ {coords (proj₁ w)} {reduced v} (C.rel-≋ {coords (proj₁ w)} {reduced v} (proj₂ w)) s)
                        (F.trans (C.iff⇒ {reduced v} {v} (λ i → rem-mod (m i) (v i Fin.zero)) s) (proj₂ (C.onto y) s))
    }
