{-# OPTIONS --safe --without-K #-}
-- Res(π, p) = Π p(αᵢ) when π = Π (X − αᵢ), stated for the polynomial π.
--
-- Over any commutative ring, `Matrix.ResultantRoot.res-split` computes Res(b, p)
-- for the monic b with a prescribed coefficient vector g built from linear
-- factors. Here b is any monic polynomial (m, g′):
--   * `res-coeff-cong`: Res(f, p) depends only on the lower coefficients
--     g₀, …, g_m of f;
--   * `res-factors`: if monic g′ ≈ₚ Π (X − αᵢ) (`linProd`), then
--     Res(π, p) = Π p(αᵢ).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8 (resultant) and Chapter VI, §5 (norm).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s)
module Matrix.ResultantFactors {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
import Matrix.Resultant as Resultant
import Matrix.ResultantBridge as Bridge
import Matrix.Companion as Companion
import Matrix.Evaluation as Evaluation
open import Matrix.ResultantRoot isRing using (Split; linProd; prodEval; res-split; split-monic)
open import Matrix.Determinant Ring using (det-cong)

-- Res(f, p) depends only on g₀, …, g_m.
res-coeff-cong : ∀ m {g g′ : ℕ → R} → (∀ i → i ≤ m → g i ≡ g′ i) → ∀ p →
  Resultant.res isRing m g p ≡ Resultant.res isRing m g′ p
res-coeff-cong m {g} {g′} agree p = det-cong (ev-cong p)
  where
  module A = Companion Ring m g
  module B = Companion Ring m g′
  module EA = Evaluation isRing A.C
  module EB = Evaluation isRing B.C

  C-cong : ∀ i j → A.C i j ≡ B.C i j
  sh-eq : ∀ X i j → A.sh X i j ≡ B.sh X i j
  sh-eq X F.zero j = refl
  sh-eq X (F.suc i) j = refl

  C-cong i j = cong₂ _+_ (sh-eq EA.I i j) (cong (λ x → (- x) * EA.I A.last j) (agree (toℕ i) (ℕ-≤ (toℕ<n i))))
    where
    open import Data.Nat.Properties using (≤-pred)
    ℕ-≤ : ∀ {a} → a ℕ.< suc m → a ≤ m
    ℕ-≤ = ≤-pred

  ev-cong : ∀ p → EA.ev p EA.≋ EB.ev p
  ev-cong [] i j = refl
  ev-cong (a ∷ p) i j = cong (λ x → a * EA.I i j + x) (EA.∙-cong {A = A.C} {A′ = B.C} C-cong (ev-cong p) i j)

-- Res(π, p) = Π p(αᵢ) for monic π with π ≈ Π (X − αᵢ) and the roots αᵢ listed.
res-factors : ∀ {as m g} → Split as m g → ∀ {g′} → Resultant.monic isRing m g′ ≈ₚ linProd as →
  ∀ p → Resultant.res isRing m g′ p ≡ prodEval as p
res-factors {as} {m} {g} s {g′} e p = trans (res-coeff-cong m agree p) (res-split s p)
  where
  e′ : Resultant.monic isRing m g′ ≈ₚ Resultant.monic isRing m g
  e′ = ≈-trans e (≈-sym (split-monic s))
  agree : ∀ i → i ≤ m → g′ i ≡ g i
  agree i le = trans (sym (Bridge.coeff-tail-below isRing m g′ (suc m) 0 i (s≤s le)))
    (trans (at e′ i) (Bridge.coeff-tail-below isRing m g (suc m) 0 i (s≤s le)))
