{-# OPTIONS --safe --without-K #-}
-- Minors lift along ring homomorphisms (rank is lower semicontinuous under specialization).
--
-- For a ring homomorphism f : R → S and a matrix M over R, every r × r minor satisfies
-- f(minor M) = minor (f ∘ M) (`Matrix.Determinant.Hom.det-hom`). Hence a nonzero minor of the specialization f ∘ M is
-- the image of a nonzero minor of M at the same rows and columns (`minor-lifts`), and if f ∘ M has a nonzero r × r
-- minor so does M (`has-minor-lifts`). With rank = the largest size of a nonzero minor this reads
-- rank (f ∘ M) ≤ rank M, and nullity (f ∘ M) ≥ nullity M. Example: f = constant term of k[t] → k, M = [[t,1],[0,t]].
-- Source: report degen_semicontinu T1 (elementary; Lang, Algebra, Ch. XIII, determinantal rank).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Matrix.MinorLifting {a b ℓa ℓb} (R : CommutativeRing a ℓa) (S : CommutativeRing b ℓb)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_)
module R = CommutativeRing R
module S = CommutativeRing S
open IsRingHomomorphism hom
import Matrix.Determinant R as DetR
import Matrix.Determinant S as DetS
open import Matrix.Determinant.Hom R S f hom using (det-hom)

-- The r × r minor of M at rows i and columns j.
minorR : ∀ {m n r} → (Fin m → Fin n → R.Carrier) → (Fin r → Fin m) → (Fin r → Fin n) → R.Carrier
minorR M i j = DetR.det (λ a b → M (i a) (j b))

minorS : ∀ {m n r} → (Fin m → Fin n → R.Carrier) → (Fin r → Fin m) → (Fin r → Fin n) → S.Carrier
minorS M i j = DetS.det (λ a b → f (M (i a) (j b)))

minor-hom : ∀ {m n r} (M : Fin m → Fin n → R.Carrier) (i : Fin r → Fin m) (j : Fin r → Fin n) →
  f (minorR M i j) S.≈ minorS M i j
minor-hom M i j = det-hom (λ a b → M (i a) (j b))

-- A nonzero minor of the specialization comes from a nonzero minor of M.
minor-lifts : ∀ {m n r} (M : Fin m → Fin n → R.Carrier) (i : Fin r → Fin m) (j : Fin r → Fin n) →
  ¬ (minorS M i j S.≈ S.0#) → ¬ (minorR M i j R.≈ R.0#)
minor-lifts M i j ne eq = ne (S.trans (S.sym (minor-hom M i j)) (S.trans (⟦⟧-cong eq) 0#-homo))

has-minor-lifts : ∀ {m n} r (M : Fin m → Fin n → R.Carrier) →
  (∃ λ (i : Fin r → Fin m) → ∃ λ (j : Fin r → Fin n) → ¬ (minorS M i j S.≈ S.0#)) →
  (∃ λ (i : Fin r → Fin m) → ∃ λ (j : Fin r → Fin n) → ¬ (minorR M i j R.≈ R.0#))
has-minor-lifts r M (i , j , ne) = i , j , minor-lifts M i j ne
