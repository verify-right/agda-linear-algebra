{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Freyd.Monic {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; trans; sym; refl; +-cong; +-assoc; +-comm; +-identityʳ; +-identityˡ; -‿inverseˡ)
open import Matrix.Base semiring
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; _⊞_; ·-distribʳ-⊞)
open Obj
open Map
open import Freyd.Kernel R using (WeakKernel; neg-cancelˡ)
open import Freyd.Cokernel semiring using (zeroMap)
open import Freyd.RelativeImage R using (Through; module Relative)
open import Freyd.RingBridge R using (negM; one; ≈P⇒≈¹; ≈¹⇒≈P; zero-·)
open import Freyd.Factor R using (Reflects)
open import Freyd.Division R using (UnitTest; module Solve)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (Dec; yes; no)
import Level

module _ {Y Z : Obj} (f : Map Y Z) where
  Mono : Set (c Level.⊔ ℓ)
  Mono = ∀ {X} (g h : Map X Y) → (f ∘ g) ≈P (f ∘ h) → g ≈P h

  reflects : Mono → Reflects f
  reflects mono {p} U (L , e) with ≈P⇒≈¹ (mono {obj p 0 O} (map U O (λ ())) (zeroMap (obj p 0 O) Y)
    (≈¹⇒≈P (one L λ i j → trans (sym (e i j)) (trans (sym (+-identityˡ _))
      (+-cong (sym (zero-· {p} (datum f) i j)) refl)))))
  ... | one K k = K , λ i j → sym (trans (k i j) (+-identityˡ _))

  monic : Reflects f → Mono
  monic reflect g h eq with ≈P⇒≈¹ eq
  ... | one L e = finish (reflect D (L , ≋-sym residual))
    where
    G = datum g
    H = datum h
    F = datum f
    D = G ⊞ negM H
    residual : D · F ≋ L · ρ Z
    residual i j = trans (·-distribʳ-⊞ G (negM H) F i j)
      (trans (+-cong (trans (e i j) (+-comm _ _)) refl)
        (trans (+-assoc _ _ _) (trans (+-cong refl (neg-cancelˡ H F i j)) (+-identityʳ _))))
    finish : Through (ρ Y) D → g ≈P h
    finish (K , k) = ≈¹⇒≈P (one K λ i j → sym
      (trans (+-cong refl (k i j)) (trans (+-comm _ _)
        (trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ _))))))

module Decide (wk : WeakKernel) (unit : UnitTest) {Y Z : Obj} (f : Map Y Z) where
  private module P = Relative wk (ρ Z) (datum f)

  test : Through (ρ Y) P.preimage → Reflects f
  test (W , e) U h with P.lift U h
  ... | K , k = K · W , ≋-trans (·-assoc K W (ρ Y))
    (≋-trans (·-cong {A = K} ≋-refl e) k)

  mono? : Dec (Mono f)
  mono? = decide (Solve.through? wk unit (ρ Y) P.preimage)
    where
    decide : Dec (Through (ρ Y) P.preimage) → Dec (Mono f)
    decide (yes h) = yes (monic f (test h))
    decide (no ne) = no λ m → ne (reflects f m P.preimage (P.rightCoefficients , ≋-sym P.agrees))
