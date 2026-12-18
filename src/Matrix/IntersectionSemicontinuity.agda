{-# OPTIONS --safe --without-K #-}
-- Intersection dimensions are upper semicontinuous under specialization, in the language of minors
-- (report degen_semicontinu, T4(2)).
--
-- For subspaces spanned by the columns of A : n × a and B : n × b, dim (col A ∩ col B) = a + b − rank [A | B]. With the
-- determinantal rank (`Rk≥ s M`: some s × s minor is nonzero), "dim ∩ ≥ k" reads "no (a + b − k + 1) × (a + b − k + 1) minor of
-- [A | B] is nonzero" (`IntDim≥`). `MinorLifting.has-minor-lifts` lifts a nonzero minor of the specialization f ∘ [A | B] to
-- [A | B]; contrapositively, a lower bound on the intersection dimension over R persists over S (`intersection-usc`).
-- This is a statement about minors only; it identifies the dimension with the determinantal rank, which for fields is
-- the rank of `LinearAlgebra.Elimination` (`LinearAlgebra.MinorRank`, `LinearAlgebra.IntersectionRank.intdim⇔rank`).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Matrix.IntersectionSemicontinuity {a b ℓa ℓb} (R : CommutativeRing a ℓa) (S : CommutativeRing b ℓb)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

open import Data.Nat.Base using (ℕ; suc; _+_; _∸_)
open import Data.Fin.Base using (Fin; splitAt)
open import Data.Sum.Base using ([_,_]′)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_)
module R = CommutativeRing R
module S = CommutativeRing S
open import Matrix.MinorLifting R S f hom using (minorR; minorS; has-minor-lifts)

-- Column concatenation [A | B].
cat : ∀ {n p q} → (Fin n → Fin p → R.Carrier) → (Fin n → Fin q → R.Carrier) → Fin n → Fin (p + q) → R.Carrier
cat A B i k = [ A i , B i ]′ (splitAt _ k)

-- Some s × s minor is nonzero (determinantal rank ≥ s), over R and over S after applying f.
RkR RkS : ∀ {m n} → ℕ → (Fin m → Fin n → R.Carrier) → Set _
RkR s M = ∃ λ i → ∃ λ j → ¬ (minorR {r = s} M i j R.≈ R.0#)
RkS s M = ∃ λ i → ∃ λ j → ¬ (minorS {r = s} M i j S.≈ S.0#)

-- dim (col A ∩ col B) ≥ k, as a bound on the determinantal rank of [A | B].
IntDimR IntDimS : ∀ {n p q} → ℕ → (Fin n → Fin p → R.Carrier) → (Fin n → Fin q → R.Carrier) → Set _
IntDimR {p = p} {q} k A B = ¬ RkR (suc (p + q ∸ k)) (cat A B)
IntDimS {p = p} {q} k A B = ¬ RkS (suc (p + q ∸ k)) (cat A B)

-- A lower bound on the intersection dimension over R holds over S.
intersection-usc : ∀ {n p q} k (A : Fin n → Fin p → R.Carrier) (B : Fin n → Fin q → R.Carrier) →
  IntDimR k A B → IntDimS k A B
intersection-usc {p = p} {q} k A B h hs = h (has-minor-lifts (suc (p + q ∸ k)) (cat A B) hs)
