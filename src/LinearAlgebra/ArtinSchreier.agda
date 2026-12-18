{-# OPTIONS --safe --without-K #-}
-- Additive Hilbert 90 (Artin–Schreier exactness) for a finite extension K/F
-- with |F| = q, [K : F] = d:
--
--   0 → F → K --(Φ − id)--> K --Tr--> F → 0,    Φ x = x^q.
--
-- * Fix Φ = F                      (`FrobeniusFixedField`)
-- * Tr (Φ x − x) = 0               (`trace-difference`)
-- * Tr y = 0 ⇒ Φ x − x = y         (`solve`, explicit x below)
-- * Tr is onto F                   (`TraceSurjective`)
--
-- Explicit solution. Pick θ with Tr θ = 1 and let sᵢ = Tr_i y = y + … + Φ^(i−1) y,
-- so Φ sᵢ + y = sᵢ₊₁ and s₀ = s_d = 0. Put S = Σ_{i<d} sᵢ·Φⁱθ. Then
-- Φ S = Σ (sᵢ₊₁ − y) Φⁱ⁺¹θ = S − y·Tr(Φθ) = S − y, so x = −S satisfies
-- Φ x − x = y. The formula uses no division, so it also covers p ∣ d.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter VI, §8,
--   Theorem 8.3 (additive Hilbert 90, in the form of Artin–Schreier theory);
--   R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.25.
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)
module LinearAlgebra.ArtinSchreier {q d Q : ℕ}
  (E : Extension q d Q) (C : Characteristic E) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open Extension E
open import LinearAlgebra.PrimeCharacteristic E using (K-ring)
open import LinearAlgebra.FrobeniusAdditive E C
open import LinearAlgebra.FrobeniusTrace E C
open import LinearAlgebra.TraceSurjective E C
open import LinearAlgebra.FrobeniusFixedField E using (fixed-preimage)
open import LinearAlgebra.FrobeniusEmbedding E using (embedded-fixed)
open CommutativeRing K-ring using (+-assoc; +-comm; +-group; distribʳ; distribˡ; +-identityˡ; +-identityʳ; zeroˡ; *-identityʳ; -‿inverseˡ; -‿inverseʳ)
open import Algebra.Properties.Group +-group using (⁻¹-involutive)
import Algebra.Properties.CommutativeSemigroup as CS
open CS (record { isCommutativeSemigroup = record
  { isSemigroup = CommutativeRing.+-isSemigroup K-ring ; comm = +-comm } })
  using (medial)
open import Algebra.Properties.Group +-group using () renaming (∙-cancelʳ to +-cancelʳ)

-- Φ − id.
δ : Fin Q → Fin Q
δ x = Φ x +K (-K x)

-- An additive map with g 0 = 0 commutes with negation.
neg-additive : ∀ (g : Fin Q → Fin Q) → (∀ a b → g (a +K b) ≡ g a +K g b) → g zeroK ≡ zeroK
  → ∀ a → g (-K a) ≡ -K g a
neg-additive g add g0 a = +-cancelʳ (g a) _ _
  (trans (sym (add (-K a) a)) (trans (cong g (-‿inverseˡ a))
    (trans g0 (sym (-‿inverseˡ (g a))))))

Φ-neg : ∀ a → Φ (-K a) ≡ -K Φ a
Φ-neg = neg-additive Φ Φ-add Φ-zero

------------------------------------------------------------------------
-- Φ commutes with the trace.

Φⁿ-comm : ∀ n x → Φⁿ n (Φ x) ≡ Φ (Φⁿ n x)
Φⁿ-comm zero x = refl
Φⁿ-comm (suc n) x = cong Φ (Φⁿ-comm n x)

Tr-comm : ∀ n x → Tr n (Φ x) ≡ Φ (Tr n x)
Tr-comm zero x = sym Φ-zero
Tr-comm (suc n) x = trans (cong₂ _+K_ (Φⁿ-comm n x) (Tr-comm n x)) (sym (Φ-add (Φⁿ n x) (Tr n x)))

Tr-zero : ∀ n → Tr n zeroK ≡ zeroK
Tr-zero zero = refl
Tr-zero (suc n) = trans (cong₂ _+K_ (Φⁿ-zero n) (Tr-zero n)) (+-identityˡ zeroK)

-- Tr (Φ x − x) = 0.
trace-difference : ∀ x → Tr d (δ x) ≡ zeroK
trace-difference x = trans (Tr-add d (Φ x) (-K x))
  (trans (cong₂ _+K_ (trans (Tr-comm d x) (Tr-fixed x)) (neg-additive (Tr d) (Tr-add d) (Tr-zero d) x))
    (-‿inverseʳ (Tr d x)))

------------------------------------------------------------------------
-- The explicit solution.

-- Φ (Tr n y) + y = Tr (n+1) y.
Tr-next : ∀ n y → Φ (Tr n y) +K y ≡ Tr (suc n) y
Tr-next n y = trans (Tr-step n y) (+-comm (Tr n y) (Φⁿ n y))

-- S y θ n = Σ_{i<n} Tr i y · Φⁱ θ.
S : Fin Q → Fin Q → ℕ → Fin Q
S y θ zero = zeroK
S y θ (suc n) = Tr n y *K Φⁿ n θ +K S y θ n

S-step : ∀ y θ n → Φ (S y θ n) +K y *K Tr n (Φ θ) ≡ S y θ (suc n)
S-step y θ zero = trans (cong₂ _+K_ Φ-zero (CommutativeRing.zeroʳ K-ring y))
  (trans (+-identityˡ zeroK) (sym (trans (cong (_+K zeroK) (zeroˡ (Φⁿ zero θ))) (+-identityˡ zeroK))))
S-step y θ (suc n) =
  trans (cong₂ _+K_ (trans (Φ-add _ _) (cong₂ _+K_ (Φ-mul (Tr n y) (Φⁿ n θ)) refl))
                    (trans (cong (y *K_) (cong₂ _+K_ (Φⁿ-comm n θ) refl)) (distribˡ y _ _)))
  (trans (medial (Φ (Tr n y) *K b) (Φ (S y θ n)) (y *K b) (y *K Tr n (Φ θ)))
    (trans (cong₂ _+K_ (sym (distribʳ b (Φ (Tr n y)) y)) (S-step y θ n))
      (cong (_+K S y θ (suc n)) (cong (_*K b) (Tr-next n y)))))
  where
  b = Φ (Φⁿ n θ)

-- A fixed element θ with Tr θ = 1.
θ : Fin Q
θ = proj₁ (tr-surjective oneF)

Tr-θ : Tr d θ ≡ oneK
Tr-θ = trans (sym (embed-tr θ)) (trans (cong embed (proj₂ (tr-surjective oneF))) embed-one)

-- If Tr y = 0, then Φ S + y = S for S = S y θ d.
S-fixed-up-to : ∀ y → Tr d y ≡ zeroK → Φ (S y θ d) +K y ≡ S y θ d
S-fixed-up-to y ty = trans (cong (Φ (S y θ d) +K_) (sym y·1))
  (trans (S-step y θ d) (trans (cong (λ t → t *K Φⁿ d θ +K S y θ d) ty)
    (trans (cong (_+K S y θ d) (zeroˡ _)) (+-identityˡ _))))
  where
  -- Tr (Φθ) = Φ (Tr θ) = Tr θ = 1
  y·1 : y *K Tr d (Φ θ) ≡ y
  y·1 = trans (cong (y *K_) (trans (Tr-comm d θ) (trans (Tr-fixed θ) Tr-θ))) (*-identityʳ y)

-- Additive Hilbert 90: every trace-zero element is Φ x − x.
solve : ∀ y → Tr d y ≡ zeroK → Σ (Fin Q) λ x → δ x ≡ y
solve y ty = -K S y θ d , proof
  where
  s = S y θ d
  proof : Φ (-K s) +K (-K (-K s)) ≡ y
  proof = trans (cong₂ _+K_ (Φ-neg s) (⁻¹-involutive s))
    (trans (cong ((-K Φ s) +K_) (sym (S-fixed-up-to y ty)))
      (trans (sym (+-assoc (-K Φ s) (Φ s) y))
        (trans (cong (_+K y) (-‿inverseˡ (Φ s))) (+-identityˡ y))))

------------------------------------------------------------------------
-- Fibres: the solutions of Φ x − x = y form a coset of F.

-- the record of a fibre, on underlying values
open CommutativeRing K-ring using (+-abelianGroup)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)
open import Algebra.Properties.Group +-group using (x∙y⁻¹≈ε⇒x≈y)

δ-add : ∀ x z → δ (x +K z) ≡ δ x +K δ z
δ-add x z = trans (cong₂ _+K_ (Φ-add x z) (sym (⁻¹-∙-comm x z)))
  (medial (Φ x) (Φ z) (-K x) (-K z))

δ-zero : δ zeroK ≡ zeroK
δ-zero = trans (cong (_+K (-K zeroK)) Φ-zero) (-‿inverseʳ zeroK)

δ-neg : ∀ a → δ (-K a) ≡ -K δ a
δ-neg = neg-additive δ δ-add δ-zero

-- ker (Φ − id) = Fix Φ.
δ-kernel : ∀ z → δ z ≡ zeroK → Φ z ≡ z
δ-kernel z = x∙y⁻¹≈ε⇒x≈y (Φ z) z

δ-embed : ∀ a → δ (embed a) ≡ zeroK
δ-embed a = trans (cong (_+K (-K embed a)) (embedded-fixed a)) (-‿inverseʳ (embed a))

module Fibre (y x₀ : Fin Q) (solves : δ x₀ ≡ y) where

  to : Fin q → Fin Q
  to a = x₀ +K embed a

  to-solves : ∀ a → δ (to a) ≡ y
  to-solves a = trans (δ-add x₀ (embed a))
    (trans (cong₂ _+K_ solves (δ-embed a)) (+-identityʳ y))

  private
    difference-fixed : ∀ x → δ x ≡ y → Φ (x +K (-K x₀)) ≡ x +K (-K x₀)
    difference-fixed x e = δ-kernel _ (trans (δ-add x (-K x₀))
      (trans (cong₂ _+K_ e (trans (δ-neg x₀) (cong -K_ solves))) (-‿inverseʳ y)))

  from : ∀ x → δ x ≡ y → Fin q
  from x e = proj₁ (fixed-preimage (x +K (-K x₀)) (difference-fixed x e))

  to-from : ∀ x (e : δ x ≡ y) → to (from x e) ≡ x
  to-from x e = trans (cong (x₀ +K_) (proj₂ (fixed-preimage _ (difference-fixed x e))))
    (trans (cong (x₀ +K_) (+-comm x (-K x₀)))
      (trans (sym (+-assoc x₀ (-K x₀) x))
        (trans (cong (_+K x) (-‿inverseʳ x₀)) (+-identityˡ x))))

  from-to : ∀ a → from (to a) (to-solves a) ≡ a
  from-to a = embed-injective
    (trans (proj₂ (fixed-preimage _ (difference-fixed (to a) (to-solves a))))
      (trans (cong (_+K (-K x₀)) (+-comm x₀ (embed a)))
        (trans (+-assoc (embed a) x₀ (-K x₀))
          (trans (cong (embed a +K_) (-‿inverseʳ x₀)) (+-identityʳ (embed a))))))
