{-# OPTIONS --safe --without-K #-}
-- The extension presentation B_φ of C by A, and its structure maps.
--
-- For φ : rel C × gen A, B_φ has generators gen A + gen C and relations
-- [[ρA, 0], [φ, ρC]]. The maps are i : A → B_φ (first generators), p : B_φ → C
-- (last generators) and, when φ = 0, a section s : C → B_φ. They satisfy
--   p ∘ i ≈ 0   and   p ∘ s ≈ id.
-- `Freyd.ExtGroup` classifies the φ up to equivalence; `Freyd.SplitExact`
-- turns a section into a retraction once exactness at B_φ and monicity of i
-- are known.
-- Reference: S. Mac Lane, Homology, Ch. III, §1; C. Weibel, An Introduction to
--   Homological Algebra, §3.4.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.ExtObject {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; semiring; refl; sym; trans; +-cong; +-identityʳ; +-identityˡ; zeroʳ; zeroˡ)
open import Matrix.Base semiring using (Matrix; sum; sum-zero; sum-cong-≋; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-identityˡ; ·-identityʳ; ·-cong; I)
open import Matrix.BlockCat semiring
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; _⊞_; ⊞-cong; ≋⇒≈P; idM)
open import Freyd.Cokernel semiring using (zeroMap)
open import Freyd.RingBridge R using (zero-·)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open Obj
open Map

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  zl : ∀ {m k n} (X : Matrix k n) → (Zm {m} {k} · X) ≋ Zm
  zl = zero-·

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  ⊞-zeroʳ : ∀ {m n} (X : Matrix m n) → (X ⊞ Zm) ≋ X
  ⊞-zeroʳ X i j = +-identityʳ _

  ⊞-zeroˡ : ∀ {m n} (X : Matrix m n) → (Zm ⊞ X) ≋ X
  ⊞-zeroˡ X i j = +-identityˡ _

module _ (A C : Obj) (φ : Matrix (rel C) (gen A)) where

  -- Relations [[ρA, 0], [φ, ρC]] on generators gen A + gen C.
  ext : Obj
  ext = obj (gen A ℕ.+ gen C) (rel A ℕ.+ rel C) (vcat (hcat (ρ A) Zm) (hcat φ (ρ C)))

  private
    Bρ = ρ ext

  -- First inclusion.
  i : Map A ext
  i = map (hcat I Zm) (hcat I Zm) respect
    where
    respect : (ρ A · hcat I Zm) ≋ (hcat I Zm · Bρ)
    respect = ≋-trans (·-hcat (ρ A) I Zm)
      (≋-trans (hcat-cong (·-identityʳ (ρ A)) (zr (ρ A)))
      (≋-sym (≋-trans (hcat-vcat I Zm (hcat (ρ A) Zm) (hcat φ (ρ C)))
        (≋-trans (⊞-cong (·-identityˡ (hcat (ρ A) Zm)) (zl (hcat φ (ρ C)))) (⊞-zeroʳ _)))))

  -- Projection.
  p : Map ext C
  p = map (vcat Zm I) (vcat Zm I) respect
    where
    respect : (Bρ · vcat Zm I) ≋ (vcat Zm I · ρ C)
    respect = ≋-trans (vcat-· (hcat (ρ A) Zm) (hcat φ (ρ C)) (vcat Zm I))
      (≋-trans (vcat-cong
        (≋-trans (hcat-vcat (ρ A) Zm Zm I) (≋-trans (⊞-cong (zr (ρ A)) (zl I)) (⊞-zeroʳ _)))
        (≋-trans (hcat-vcat φ (ρ C) Zm I) (≋-trans (⊞-cong (zr φ) (·-identityʳ (ρ C))) (⊞-zeroˡ _))))
      (≋-sym (≋-trans (vcat-· Zm I (ρ C)) (vcat-cong (zl (ρ C)) (·-identityˡ (ρ C))))))

  -- p ∘ i ≈ 0.
  p∘i : (p ∘ i) ≈P zeroMap A C
  p∘i = ≋⇒≈P (≋-trans (hcat-vcat I Zm Zm I) (≋-trans (⊞-cong (zr I) (zl I)) (⊞-zeroʳ _)))

  -- A trivial cocycle gives a section of p.
  module _ (φ≋0 : φ ≋ Zm) where
    s : Map C ext
    s = map (hcat Zm I) (hcat Zm I) respect
      where
      respect : (ρ C · hcat Zm I) ≋ (hcat Zm I · Bρ)
      respect = ≋-trans (·-hcat (ρ C) Zm I)
        (≋-trans (hcat-cong (zr (ρ C)) (·-identityʳ (ρ C)))
        (≋-sym (≋-trans (hcat-vcat Zm I (hcat (ρ A) Zm) (hcat φ (ρ C)))
          (≋-trans (⊞-cong (zl (hcat (ρ A) Zm)) (·-identityˡ (hcat φ (ρ C)))) (≋-trans (⊞-zeroˡ _) (hcat-cong φ≋0 ≋-refl))))))

    -- p ∘ s ≈ id.
    p∘s : (p ∘ s) ≈P idM C
    p∘s = ≋⇒≈P (≋-trans (hcat-vcat (Zm {gen C} {gen A}) (I {gen C}) (Zm {gen A} {gen C}) (I {gen C}))
      (≋-trans (⊞-cong (zr (Zm {gen C} {gen A})) (·-identityˡ (I {gen C}))) (⊞-zeroˡ _)))
