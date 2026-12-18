{-# OPTIONS --safe --without-K #-}
-- Compound matrices commute with ring homomorphisms.
-- For f : R → S, f(det A_{I,J}) = det (f∘A)_{I,J} (`minor-hom`), by
-- `Matrix.Determinant.Hom.D-hom`. Hence C_d(f∘A) = f∘C_d(A).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Matrix.Compound.BaseChange {c ℓ c′ ℓ′} (R : CommutativeRing c ℓ) (S : CommutativeRing c′ ℓ′)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (map)
open import Data.Vec.Properties using (map-∘)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
import Matrix.Determinant S as DS
open import Matrix.Determinant.Hom R S f hom using (D-hom)
open import Matrix.CauchyBinet R using (restrict)
open import Matrix.Compound R using (Word; minor)
import Matrix.Compound S as CS

private
  variable m n d : ℕ

minor-hom : (A : Matrix m n) (I : Word m d) (J : Word n d) →
  CommutativeRing._≈_ S (f (minor A I J)) (CS.minor (λ i j → f (A i j)) I J)
minor-hom A I J = CommutativeRing.trans S (D-hom (map (λ i → restrict J (A i)) I))
  (CommutativeRing.reflexive S (P.cong DS.D (P.sym (map-∘ (λ r j → f (r j)) (λ i → restrict J (A i)) I))))
