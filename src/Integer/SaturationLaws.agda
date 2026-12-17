{-# OPTIONS --safe --without-K #-}
-- Saturated image inclusion is a preorder preserved by linear maps.
module Integer.SaturationLaws where

open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Integer.Base using (+_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Freyd.ColumnImage Z.+-*-commutativeRing using (Image)
open import Integer.BatchMembership using (Bounded; linear; apply)

private
  variable m n p r : ℕ

include : (A : Matrix m n) (B : Matrix m p) → Image A B → Bounded A B
include A B (X , e) = 0 , X , λ i j → trans (e i j) (sym (Z.*-identityʳ _))

reflexive : (A : Matrix m n) → Bounded A A
reflexive A = include A A (I , ·-identityʳ A)

map : (F : Matrix r m) (A : Matrix m n) (B : Matrix m p) →
  Bounded A B → Bounded (F · A) (F · B)
map F A B (d , X , e) = d , X , ≋-trans (·-assoc F A X)
  (≋-trans (·-cong {A = F} ≋-refl e) (linear F (+ suc d) B))

compose : (A : Matrix m n) (B : Matrix m p) (C : Matrix m r) →
  Bounded A B → Bounded B C → Bounded A C
compose A B C h (d , Y , e) with apply A B h Y
... | k , X , eq = (k N.+ d N.* suc k) , X , λ i j →
  trans (eq i j) (trans (cong (_* + suc k) (e i j))
    (trans (Z.*-assoc (C i j) (+ suc d) (+ suc k))
      (cong (C i j *_) (sym (Z.pos-* (suc d) (suc k))))))
