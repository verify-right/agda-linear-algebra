{-# OPTIONS --safe --without-K #-}
-- Transfer of a resultant identity along an injective ring homomorphism h : R → S.
-- If Res(f₀, P) = (−1)^N · Res(P, f₀) holds in S for the images, with N = (m₀ + 1)(d + 1),
-- it holds in R. The hypotheses are equations between resultants in S; no tower data appears.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _*_)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Matrix.Resultant as Resultant
module LinearAlgebra.FiniteFieldResultantSymmetryGen
  {R S : Set} {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  {_⊕ˢ_ _⊗ˢ_ : S → S → S} {⊖ˢ_ : S → S} {𝟘ˢ 𝟙ˢ : S}
  (isR : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (isS : IsCommutativeRing _≡_ _⊕ˢ_ _⊗ˢ_ ⊖ˢ_ 𝟘ˢ 𝟙ˢ)
  (h : R → S) (h-mul : ∀ a b → h (a ⊗ b) ≡ h a ⊗ˢ h b) (h-one : h 𝟙 ≡ 𝟙ˢ)
  (h-neg : ∀ a → h (⊖ a) ≡ ⊖ˢ h a) (h-inj : ∀ {a b} → h a ≡ h b → a ≡ b)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (record { isCommutativeRing = isR })) using () renaming (_^_ to _^R_) public
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (record { isCommutativeRing = isS })) using () renaming (_^_ to _^S_)
open import Algebra.MultipleHomomorphism (CommutativeRing.*-monoid (record { isCommutativeRing = isR }))
  (CommutativeRing.*-monoid (record { isCommutativeRing = isS })) h h-mul h-one using (×-hom)

h-^ : ∀ t a → h (a ^R t) ≡ h a ^S t
h-^ = ×-hom

h-neg-^ : ∀ t → h ((⊖ 𝟙) ^R t) ≡ (⊖ˢ 𝟙ˢ) ^S t
h-neg-^ t = trans (h-^ t (⊖ 𝟙)) (cong (_^S t) (trans (h-neg 𝟙) (cong ⊖ˢ_ h-one)))

res-symmetry-transfer : ∀ (m₀ d : ℕ) (g₀ : ℕ → R) (cR : ℕ → R) (cS : ℕ → S) (P f : List R) (Q mf : List S)
  (Mf Mπ : List S) (pw : S) →
  h (Resultant.res isR m₀ g₀ P) ≡ Resultant.res isS m₀ (λ k → h (g₀ k)) Q →
  Resultant.res isS m₀ (λ k → h (g₀ k)) Q ≡ Resultant.res isS m₀ (λ k → h (g₀ k)) Mπ →
  Resultant.res isS m₀ (λ k → h (g₀ k)) Mπ ≡ pw ⊗ˢ Resultant.res isS d cS Mf →
  Resultant.res isS d cS Mf ≡ Resultant.res isS d cS mf →
  h (Resultant.res isR d cR f) ≡ Resultant.res isS d cS mf →
  h ((⊖ 𝟙) ^R (suc m₀ * suc d)) ≡ pw →
  Resultant.res isR m₀ g₀ P ≡ ((⊖ 𝟙) ^R (suc m₀ * suc d)) ⊗ Resultant.res isR d cR f
res-symmetry-transfer m₀ d g₀ cR cS P f Q mf Mf Mπ pw s1 s2 sV s4 s5 hp = h-inj (trans s1 (trans s2 (trans sV
  (trans (cong₂ _⊗ˢ_ (sym hp) (trans s4 (sym s5)))
         (sym (h-mul _ _))))))
