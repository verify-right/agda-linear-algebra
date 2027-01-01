{-# OPTIONS --safe --without-K #-}
-- L(T) of the quadratic character has no coefficients above degree 2g, for d = 2g + 1.
--
-- Instance of `Matrix.ResultantWeightVanishing.Lcoeff-vanishes`: R a finite field of odd
-- cardinality (units U, |U| = h + h, −1 ≠ 1) enumerated by Fin q, ψ = χ the quadratic
-- character (`LinearAlgebra.FiniteFieldQuadraticCharacter`), s a nonsquare (χ s = −1), and
-- the finite sum `Algebra.VectorSumFin.finiteSum`. For f₀ monic of degree d = m + 1 = 2j + 1
-- with coefficients g, and c ∈ R, the coefficients
--   Lcoeff n = Σ_{b monic, deg b = n} χ(c^n · Res(f₀, b))
-- satisfy Lcoeff 0 = 1 and Lcoeff n = 0 for n ≥ d.
-- Reference: the argument of Rosen, Number Theory in Function Fields, GTM 210, Chapter 4.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.List.Base using (List; length)

module Matrix.QuadraticLVanishing {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ x → from (to x) ≡ x) (to-from : ∀ i → to (from i) ≡ i)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.VectorSumFin to from from-to to-from using (finiteSum)
open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial using (UnitList)
open import LinearAlgebra.FiniteFieldQuadraticCharacter isField _≟_ inverse nontrivial
  using (χ; χ-mul; χ-nonsquare; χ-square; nonsquare)
open import Algebra.Properties.CommutativeSemiring.Exp (CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })) using (_^_)
private module K = CommutativeRing (record { isCommutativeRing = isField })

module _ {U : List A} (units : UnitList U)
  (h : ℕ) (h>0 : 0 ℕ.< h) (len : length U ≡ h ℕ.+ h) (neg : (⊖ 𝟙) ≢ 𝟙)
  (m : ℕ) (g : ℕ → A) (c : A) (j : ℕ) (m≡j+j : m ≡ j ℕ.+ j)
  where

  ψ = χ units h h>0 len neg

  ns : Σ A λ a → (a ≢ 𝟘) × (a ^ h ≢ 𝟙)
  ns = nonsquare units h h>0 len neg

  one-pow : ∀ k → 𝟙 ^ k ≡ 𝟙
  one-pow zero = refl
  one-pow (suc k) = trans (K.*-identityˡ (𝟙 ^ k)) (one-pow k)

  ψ-one : ψ 𝟙 ≡ ℤ.+ 1
  ψ-one = χ-square units h h>0 len neg nontrivial (one-pow h)

  s = proj₁ ns
  s≢0 = proj₁ (proj₂ ns)

  s⁻¹ = proj₁ (inverse s s≢0)
  ss⁻¹ : s ⊗ s⁻¹ ≡ 𝟙
  ss⁻¹ = proj₂ (inverse s s≢0)
  s⁻¹s : s⁻¹ ⊗ s ≡ 𝟙
  s⁻¹s = trans (K.*-comm s⁻¹ s) ss⁻¹

  ψ-s : ψ s ≡ ℤ.-[1+ 0 ]
  ψ-s = χ-nonsquare units h h>0 len neg s≢0 (proj₂ (proj₂ ns))

  open import Matrix.ResultantWeightVanishing isField m g c
    ψ (χ-mul units h h>0 len neg) ψ-one finiteSum s s⁻¹ s⁻¹s ss⁻¹ ψ-s j m≡j+j
    public
