{-# OPTIONS --safe --without-K #-}
-- Arithmetic tensor geometry, Theorem 2.1, grouping shared indices at a cut.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
-- On each side retain one occurrence of every index and put all extra
-- occurrences last. The extra coordinates must copy the retained ones.
module Matrix.SharedIndexProduct where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (combine-injectiveˡ; combine-remQuot)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.RationalAMGM using (qsum-cong)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (I; delta-right)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing) using (I-combine)
open import Matrix.SharedIdentity using (Embedding; embed; extend; module Blocks)

size : List ℕ → ℕ
size [] = 1
size (d ∷ ds) = d N.* size ds

-- Multiply the individual equality tests, including the empty product.
matches : (ds : List ℕ) → Fin (size ds) → Fin (size ds) → ℚ
matches [] _ _ = 1ℚ
matches (d ∷ ds) x y = I (proj₁ u) (proj₁ v) * matches ds (proj₂ u) (proj₂ v)
  where
  u = remQuot {d} (size ds) x
  v = remQuot {d} (size ds) y

matches-I : ∀ ds x y → matches ds x y ≡ I x y
matches-I [] zero zero = refl
matches-I (d ∷ ds) x y = trans (cong (I (proj₁ u) (proj₁ v) *_) (matches-I ds (proj₂ u) (proj₂ v)))
  (trans (sym (I-combine (proj₁ u) (proj₁ v) (proj₂ u) (proj₂ v)))
    (cong₂ I (combine-remQuot {d} (size ds) x) (combine-remQuot {d} (size ds) y)))
  where
  u = remQuot {d} (size ds) x
  v = remQuot {d} (size ds) y

graph : ∀ {m n} → (Fin m → Fin n) → Embedding m (m N.* n)
graph f = embed (λ i → combine i (f i)) (λ {i} {j} → combine-injectiveˡ i (f i) j (f j))

-- Zero extension along the graph imposes precisely the copy constraints.
graph-entry : ∀ {m} ds (f : Fin m → Fin (size ds)) g i j →
  extend (graph f) g (combine i j) ≡ g i * matches ds (f i) j
graph-entry ds f g i j = trans (qsum-cong step)
  (trans (delta-right i (λ k → g k * I (f k) j)) (cong (g i *_) (sym (matches-I ds (f i) j))))
  where
  step : ∀ k → g k * I (combine k (f k)) (combine i j) ≡ g k * I (f k) j * I k i
  step k = trans (cong (g k *_) (trans (I-combine k i (f k) j) (Q.*-comm (I k i) (I (f k) j))))
    (sym (Q.*-assoc (g k) (I (f k) j) (I k i)))

-- For a shared-index tensor, L and R project the first occurrences
-- onto the requested copies. The proof works for arbitrary functions.
module Product (a b : ℕ) (cross left right : List ℕ)
  (L : Fin (a N.* size cross) → Fin (size left))
  (R : Fin (b N.* size cross) → Fin (size right)) where
  module S = Blocks {a} {b} {r = size cross} (graph L) (graph R)

  entry : ∀ x y i j → S.shared (combine x i) (combine y j) ≡
    (matches cross (proj₂ (remQuot {a} (size cross) x)) (proj₂ (remQuot {b} (size cross) y))
      * matches right (R y) j) * matches left (L x) i
  entry x y i j = trans (graph-entry left L (λ p → extend (graph R) (S.grouped p) (combine y j)) x i)
    (cong (_* matches left (L x) i) (trans (graph-entry right R (S.grouped x) y j)
      (cong (_* matches right (R y) j) (sym (matches-I cross
        (proj₂ (remQuot {a} (size cross) x)) (proj₂ (remQuot {b} (size cross) y)))))))
