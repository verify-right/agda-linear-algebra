{-# OPTIONS --safe --without-K #-}
-- Res(f₀, P) = (−1)^N Res(P, f₀) over R, from the same identity over S for the images under an injective
-- ring homomorphism h : R → S. Over S, P has degree d + 1 with lower coefficients cS and splits into linear
-- factors, so `Matrix.ResultantSymmetryFactors` applies. Everything is stated for abstract rings R and S.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _*_)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)
import Matrix.Resultant as Resultant
import Matrix.ResultantBridge as Bridge
import Matrix.ResultantSymmetryFactors as SymF
import Matrix.ResultantFactors as ResultantFactors
module LinearAlgebra.FiniteFieldResultantSymmetryCore
  {R S : Set} {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  {_⊕ˢ_ _⊗ˢ_ : S → S → S} {⊖ˢ_ : S → S} {𝟘ˢ 𝟙ˢ : S}
  (isR : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (isS : IsCommutativeRing _≡_ _⊕ˢ_ _⊗ˢ_ ⊖ˢ_ 𝟘ˢ 𝟙ˢ)
  (h : R → S) (h-mul : ∀ a b → h (a ⊗ b) ≡ h a ⊗ˢ h b) (h-one : h 𝟙 ≡ 𝟙ˢ)
  (h-neg : ∀ a → h (⊖ a) ≡ ⊖ˢ h a) (h-inj : ∀ {a b} → h a ≡ h b → a ≡ b)
  where

import Algebra.Polynomial.Base isS as PS
open import Matrix.ResultantRoot isS using (Split; linProd)
import LinearAlgebra.FiniteFieldResultantSymmetryGen isR isS h h-mul h-one h-neg h-inj as Gen
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (record { isCommutativeRing = isS })) using () renaming (_^_ to _^S_)

module _ (m₀ d : ℕ) (g₀ : ℕ → R) (cR : ℕ → R) (cS cV : ℕ → S) (P f : List R) (Q mf : List S)
  {as : List S} {gs : ℕ → S} (sp : Split as d gs)
  (vi : Resultant.monic isS d cV PS.≈ₚ linProd as)
  (s1 : h (Resultant.res isR m₀ g₀ P) ≡ Resultant.res isS m₀ (λ k → h (g₀ k)) Q)
  (q≈ : Q PS.≈ₚ Resultant.monic isS d cV)
  (agree : ∀ i → i ℕ.≤ d → cS i ≡ cV i)
  (mf≈ : Resultant.monic isS m₀ (λ k → h (g₀ k)) PS.≈ₚ mf)
  (s5 : h (Resultant.res isR d cR f) ≡ Resultant.res isS d cS mf)
  where
  private
    module SF = SymF isS
    module RFC = ResultantFactors isS
    module SFs = SF.Sym m₀ (λ k → h (g₀ k))
    module BB = Bridge isS m₀ (λ k → h (g₀ k))

  res-symmetry-core : Resultant.res isR m₀ g₀ P ≡ ((⊖ 𝟙) Gen.^R (suc m₀ * suc d)) ⊗ Resultant.res isR d cR f
  res-symmetry-core = Gen.res-symmetry-transfer m₀ d g₀ cR cV P f Q mf
    (Resultant.monic isS m₀ (λ k → h (g₀ k))) (Resultant.monic isS d cV) _
    s1 (BB.res-cong q≈) (SFs.res-symmetry-factors sp {cV} vi)
    (Bridge.res-cong isS d cV mf≈) (trans s5 (RFC.res-coeff-cong d agree mf)) (Gen.h-neg-^ (suc m₀ * suc d))
