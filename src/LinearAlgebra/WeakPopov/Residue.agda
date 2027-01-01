{-# OPTIONS --safe --without-K #-}
-- Rows divided by their degrees are a basis over the valuation ring at infinity.
--
-- Write t = 1/x. For p ∈ K[x] and d ∈ ℕ the reversal rev d p ∈ K[t] has coefficients
-- coeff (rev d p) i = coeff p (d − i) for i ≤ d and 0 above d (`coeff-rev`, `rev-above`);
-- when deg p ≤ d it is x^{−d}·p written in t, i.e. p(x) = x^d·(rev d p)(1/x).
-- Its constant term is the coefficient of x^d (`rev-residue`). On degree ≤ d it is an involution
-- (`rev-involutive`), so a matrix with row degrees ≤ ρᵢ is recovered from R (`rows-recovered`).
--
-- `residue-unit`: let B be an n×n matrix over K[x] and ρᵢ ∈ ℕ, and let Lᵢⱼ be the coefficient of
-- x^{ρᵢ} in Bᵢⱼ. If det L ≠ 0 then the matrix R with Rᵢⱼ = rev ρᵢ Bᵢⱼ, viewed over the local ring
-- O = K[t]_(t) (`Algebra.Polynomial.LocalAtZero`), has a unit determinant and a right inverse over O.
-- When row i of B has degree ≤ ρᵢ, R = diag(x^{−ρᵢ})·B, so the rows x^{−ρᵢ}·Bᵢ are an O-basis of
-- the O-lattice they span: this is the R∞-basis claim of a reduced basis (Hess, Lemma 4.2,
-- Cor. 4.3, with R∞ = O under t = 1/x).
-- Proof: evaluation at t = 0 is a ring homomorphism K[t] → K, so it commutes with det
-- (`Matrix.Determinant.Hom.det-hom`) and sends R to L. Hence det R has nonzero constant term and is
-- a unit of O (`unit`); embedding K[t] → O also commutes with det; a matrix with a unit determinant
-- has a right inverse (`LinearAlgebra.UnitTriangularInverse.det-unit-inverse`), which is two-sided
-- (`residue-invertible`).
--
-- Reference: F. Hess, Computing Riemann–Roch spaces in algebraic function fields and related
--   topics, J. Symbolic Comput. 33 (2002) 425–445, doi:10.1006/jsco.2001.0513, §4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov.Residue {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.LocalAtZero isField _≟_ inverse 1≢0
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _∸_; z≤n; s≤s)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
import Data.Nat.Properties as NP
open import Relation.Nullary using (yes; no)
open import Polynomial.UnitNodeVanishing Ring using (Lt)
import Matrix.Determinant.Hom
import Matrix.Determinant
import Matrix.Base

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  module L = CommutativeRing localRing

------------------------------------------------------------------------
-- Reversal.

rev : ℕ → Poly → Poly
rev zero p = const (coeff p 0)
rev (suc d) p = coeff p (suc d) ∷ rev d p

coeff-rev : ∀ d p i → i ≤ d → coeff (rev d p) i ≡ coeff p (d ∸ i)
coeff-rev zero p zero z≤n = P.refl
coeff-rev (suc d) p zero z≤n = P.refl
coeff-rev (suc d) p (suc i) (s≤s le) = coeff-rev d p i le

rev-above : ∀ d p i → d < i → coeff (rev d p) i ≡ 0#
rev-above zero p (suc i) (s≤s z≤n) = P.refl
rev-above (suc d) p (suc i) (s≤s lt) = rev-above d p i lt

------------------------------------------------------------------------
-- Evaluation at t = 0 and the embedding K[t] → O are ring homomorphisms.

ev0 : Poly → A
ev0 p = eval p 0#

ev0-hom : IsRingHomomorphism (CommutativeRing.rawRing polyRing) (CommutativeRing.rawRing Ring) ev0
ev0-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = eval-cong 0# }
          ; homo = λ p q → eval-+ p q 0# }
        ; ε-homo = P.refl }
      ; *-homo = λ p q → eval-* p q 0# }
    ; 1#-homo = eval-const 1# 0# }
  ; -‿homo = λ p → eval-neg p 0# }

embed-hom : IsRingHomomorphism (CommutativeRing.rawRing polyRing) (CommutativeRing.rawRing localRing) embed
embed-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = embed-cong }
          ; homo = embed-+ }
        ; ε-homo = ≈-refl }
      ; *-homo = embed-* }
    ; 1#-homo = ≈-refl }
  ; -‿homo = λ p → ≈-refl }

private
  module HE = Matrix.Determinant.Hom polyRing Ring ev0 ev0-hom
  module HL = Matrix.Determinant.Hom polyRing localRing embed embed-hom
  module DK = Matrix.Determinant Ring
  module DP = Matrix.Determinant polyRing
  module DO = Matrix.Determinant localRing

open Matrix.Base (CommutativeRing.semiring localRing) using () renaming (Matrix to MatrixO; _·_ to _·ᴼ_; _≋_ to _≋ᴼ_; I to Iᴼ)
open import LinearAlgebra.UnitTriangularInverse localRing using (det-unit-inverse)
open import LinearAlgebra.SquareInverse localRing using (left⇒right)
open import Matrix.Equivalence localRing using (Invertible)
import Matrix.InvertibleBasis

-- The constant term of rev d p is the coefficient of x^d.
rev-residue : ∀ d p → ev0 (rev d p) ≡ coeff p d
rev-residue zero p = P.trans (F.+-congˡ (F.zeroˡ _)) (F.+-identityʳ _)
rev-residue (suc d) p = P.trans (F.+-congˡ (F.zeroˡ _)) (F.+-identityʳ _)

-- Reversal is an involution on polynomials of degree ≤ d: p(x) = x^d·(rev d p)(1/x) and back.
rev-involutive : ∀ d p → Lt (suc d) p → rev d (rev d p) ≈ₚ p
rev-involutive d p lt = coeffs go
  where
  go : ∀ i → coeff (rev d (rev d p)) i ≡ coeff p i
  go i with i NP.≤? d
  ... | yes i≤d = P.trans (coeff-rev d (rev d p) i i≤d) (P.trans (coeff-rev d p (d ∸ i) (NP.m∸n≤m d i))
        (P.cong (coeff p) (NP.m∸[m∸n]≡n i≤d)))
  ... | no i≰d = P.trans (rev-above d (rev d p) i (NP.≰⇒> i≰d)) (P.sym (lt i (NP.≰⇒> i≰d)))

-- Rows of degree ≤ ρᵢ are recovered from their reversals: Bᵢⱼ = rev ρᵢ Rᵢⱼ, i.e. B = diag(x^{ρᵢ})·R(1/x).
rows-recovered : ∀ {n} (B : Fin n → Fin n → Poly) (ρ : Fin n → ℕ) → (∀ i j → Lt (suc (ρ i)) (B i j)) →
  ∀ i j → rev (ρ i) (rev (ρ i) (B i j)) ≈ₚ B i j
rows-recovered B ρ lt i j = rev-involutive (ρ i) (B i j) (lt i j)

------------------------------------------------------------------------
-- The residue criterion.

module _ {n : ℕ} (B : Fin n → Fin n → Poly) (ρ : Fin n → ℕ) where

  -- Lᵢⱼ = coefficient of x^{ρᵢ} in Bᵢⱼ.
  leading-matrix : Fin n → Fin n → A
  leading-matrix i j = coeff (B i j) (ρ i)

  -- Rᵢⱼ = rev ρᵢ Bᵢⱼ ∈ K[t].
  reversed : Fin n → Fin n → Poly
  reversed i j = rev (ρ i) (B i j)

  -- Its residue at t = 0 is L: ev0 (det R) = det L.
  det-residue : ev0 (DP.det reversed) ≡ DK.det leading-matrix
  det-residue = P.trans (HE.det-hom reversed) (DK.det-cong λ i j → rev-residue (ρ i) (B i j))

  -- R over O.
  reversedᴼ : MatrixO n n
  reversedᴼ i j = embed (reversed i j)

  module _ (nz : DK.det leading-matrix ≢ 0#) where
    private
      δ = DP.det reversed
      regular-δ : Regular δ
      regular-δ z = nz (P.trans (P.sym det-residue) (P.trans (eval-cong-0 δ) z))
        where
        eval-cong-0 : ∀ p → ev0 p ≡ coeff p 0
        eval-cong-0 [] = P.refl
        eval-cong-0 (a ∷ p) = P.trans (F.+-congˡ (F.zeroˡ _)) (F.+-identityʳ _)
      u = proj₁ (unit (embed δ) regular-δ)
      det≈ : DO.det reversedᴼ ≈ᴸ embed δ
      det≈ = ≈ᴸ-sym {embed δ} {DO.det reversedᴼ} (HL.det-hom reversed)

    -- det R is a unit of O.
    residue-unit : DO.det reversedᴼ *ᴸ u ≈ᴸ 1ᴸ
    residue-unit = ≈ᴸ-trans {DO.det reversedᴼ *ᴸ u} {embed δ *ᴸ u} {1ᴸ}
      (*ᴸ-cong {DO.det reversedᴼ} {embed δ} {u} {u} det≈ (≈ᴸ-refl {u})) (proj₂ (unit (embed δ) regular-δ))

    -- R has a right inverse over O.
    residue-inverse : ∃ λ S → (reversedᴼ ·ᴼ S) ≋ᴼ Iᴼ
    residue-inverse = det-unit-inverse reversedᴼ u residue-unit

    -- R is invertible over O: its right inverse is also a left inverse (`LinearAlgebra.SquareInverse.left⇒right`).
    residue-invertible : Invertible reversedᴼ
    residue-invertible = record
      { inverse = proj₁ residue-inverse
      ; left = left⇒right (proj₁ residue-inverse) reversedᴼ (proj₂ residue-inverse)
      ; right = proj₂ residue-inverse }

    -- The rows of R are an O-basis of O^n: every row vector over O is a unique O-combination of them.
    -- When row i of B has degree ≤ ρᵢ these rows are x^{−ρᵢ}·Bᵢ in t = 1/x (`rows-recovered`).
    residue-spans : (w : MatrixO 1 n) → ∃ λ a → (a ·ᴼ reversedᴼ) ≋ᴼ w
    residue-spans w = w ·ᴼ Invertible.inverse residue-invertible , Matrix.InvertibleBasis.spans localRing residue-invertible w

    residue-unique : (a b : MatrixO 1 n) → (a ·ᴼ reversedᴼ) ≋ᴼ (b ·ᴼ reversedᴼ) → a ≋ᴼ b
    residue-unique = Matrix.InvertibleBasis.unique localRing residue-invertible
