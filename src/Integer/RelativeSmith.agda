{-# OPTIONS --safe --without-K #-}
-- Saturation and preimage commute, with the same multiplier.
-- TauCeti Submodule.comap_saturation and saturation_eq_comap_torsion'
-- (46e44f31), specialized to positive integer multipliers.
module Integer.RelativeSmith where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Freyd.ColumnImage Z.+-*-commutativeRing using (Image; Modulo; module Quotient)
open import Integer.WeakKernel using (integerWeakKernel)
open import Integer.BatchMembership using (scaled; linear; Bounded; apply; bounded?)
open import Integer.Smith using (Result; smith)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Relation.Nullary using (Dec; yes; no)

private
  variable m n p : ℕ

-- Torsion in the cokernel, using actual representatives and boundary witnesses.
torsion : (A : Matrix m n) (Y : Matrix m p) →
  Bounded A Y ⇔ (∃ λ k → Modulo A (scaled (+ suc k) Y) O)
torsion A Y = mk⇔
  (λ (k , X , e) → k , X , λ i j → trans (sym (e i j)) (sym (Z.+-identityʳ _)))
  (λ (k , X , e) → k , X , λ i j → trans (sym (Z.+-identityʳ _)) (sym (e i j)))

module Relative {m a b} (A : Matrix m a) (B : Matrix m b) where
  open Quotient integerWeakKernel A B public

  certificate : Result relations
  certificate = smith relations

  comap-at : (Y : Matrix b p) (d : ℤ) →
    Image A (scaled d (B · Y)) ⇔ Image relations (scaled d Y)
  comap-at Y d = mk⇔
    (λ (U , e) → lift (scaled d Y) (U , ≋-trans e (≋-sym (linear B d Y))))
    (λ h → let U , e = realize (scaled d Y) h in U , ≋-trans e (linear B d Y))

  comap : (Y : Matrix b p) → Bounded A (B · Y) ⇔ Bounded relations Y
  comap Y = mk⇔
    (λ (k , h) → k , Equivalence.to (comap-at Y (+ suc k)) h)
    (λ (k , h) → k , Equivalence.from (comap-at Y (+ suc k)) h)

  full : Bounded A B → ∀ (Y : Matrix b 1) → Bounded relations Y
  full h Y = Equivalence.to (comap Y) (apply A B h Y)

  complete : (∀ (Y : Matrix b 1) → Bounded A (B · Y)) → ∀ (Y : Matrix b 1) → Bounded relations Y
  complete h Y = Equivalence.to (comap Y) (h Y)

  full? : Dec (∀ (Y : Matrix b 1) → Bounded relations Y)
  full? = decide (bounded? A B)
    where
    open import Integer.BatchMembership using (combine; column)
    decide : Dec (Bounded A B) → Dec (∀ (Y : Matrix b 1) → Bounded relations Y)
    decide (yes h) = yes (full h)
    decide (no ne) = no λ h → ne (combine A B λ j →
      let k , X , eq = Equivalence.from (comap (column I j)) (h (column I j))
      in k , X , λ i l → trans (eq i l) (cong (Data.Integer.Base._* (+ suc k)) (·-identityʳ B i j)))
      where open import Relation.Binary.PropositionalEquality using (cong)
