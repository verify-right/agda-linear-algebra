{-# OPTIONS --safe --without-K #-}
-- CoqEAL theory/coherent.v, dvdmxP, and theory/fpmod.v, eqmor.
-- Project the kernel once per right-hand row. Testing whether the
-- resulting ideal contains 1 suffices, even without decidable equality.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.Division {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; -_; 1#; semiring; trans; sym; refl;
  +-assoc; +-identityʳ; +-identityˡ; +-cong; -‿inverseʳ; -‿inverseˡ)
open import Matrix.Base semiring
open import Freyd.Kernel R using (WeakKernel)
open import Freyd.RelativeImage R using (Through; module Multipliers)
open import Freyd.Presentation semiring using (Obj; Map; _≈P_; _⊞_)
open import Freyd.RingBridge R using (negM; one; ≈P⇒≈¹; ≈¹⇒≈P)
open Obj
open Map
open import Data.Fin.Base using (Fin; zero)
open import Data.Fin.Properties using (all?)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (Dec; yes; no)
import Level
import Data.Empty

UnitTest : Set (c Level.⊔ ℓ)
UnitTest = ∀ {k} (g : Fin k → Carrier) →
  Dec (∃ λ (v : Fin k → Carrier) → sum (λ i → v i * g i) ≈ 1#)

module Solve (wk : WeakKernel) (unit : UnitTest) where
  row? : ∀ {a n} (A : Matrix a n) (Y : Matrix 1 n) → Dec (Through A Y)
  row? A Y = decide (unit M.values)
    where
    module M = Multipliers wk A Y
    eq : M.scalar 1# · Y ≋ Y
    eq zero = ·-identityˡ Y zero
    decide : Dec (M.InIdeal 1#) → Dec (Through A Y)
    decide (yes h) with Equivalence.to (M.ideal 1#) h
    ... | U , e = yes (U , ≋-trans e eq)
    decide (no ne) = no λ { (U , e) → ne (Equivalence.from (M.ideal 1#)
      (U , ≋-trans e (≋-sym eq))) }

  through? : ∀ {a n p} (A : Matrix a n) (B : Matrix p n) → Dec (Through A B)
  through? {p = p} A B with all? {n = p} (λ i → row? A (λ _ → B i))
  ... | yes h = yes ((λ i → proj₁ (h i) zero) , λ i → proj₂ (h i) zero)
  ... | no ne = no λ { (U , e) → ne (λ i → (λ _ → U i) , λ _ → e i) }

  equal? : ∀ {A B} (f g : Map A B) → Dec (f ≈P g)
  equal? {B = B} f g with through? (ρ B) (negM (datum g) ⊞ datum f)
  ... | yes (U , e) = yes (≈¹⇒≈P (one U λ i j →
    trans (sym (+-identityˡ _)) (trans (+-cong (sym (-‿inverseʳ _)) refl)
      (trans (+-assoc _ _ _) (+-cong refl (sym (e i j)))))))
  ... | no ne = no λ h → reject (≈P⇒≈¹ h)
    where
    open import Freyd.RingBridge R using (_≈¹_)
    reject : f ≈¹ g → Data.Empty.⊥
    reject (one U e) = ne (U , λ i j → sym (trans (+-cong refl (e i j))
      (trans (sym (+-assoc _ _ _)) (trans (+-cong (-‿inverseˡ _) refl) (+-identityˡ _)))))
