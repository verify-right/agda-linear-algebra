{-# OPTIONS --safe --without-K #-}
-- Minors of a diagonal matrix with k extra rows.
--
-- Let D = diag d be n × n and G a k × n matrix. A square minor of the stacked
-- matrix [D ; G] that uses the rows a₁,…,a_t of D is divisible by d_{a₁}⋯d_{a_t}:
-- in row a the only entry is d_a·1, so the factor d_a leaves the row
-- (`Matrix.Determinant.det-row-scale`), and rows of G are unchanged.
-- With at most k rows taken from G, the minor is divisible by the product of
-- all but at most k of the d_a. This is the elementary step of the upper
-- bound "length of a k-generated submodule ≤ sum of the k largest exponents"
-- (S. Lang, Algebra, rev. 3rd ed., Ch. XIII, §4, determinantal divisors).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.StackedMinorDivisor {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; splitAt)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Product.Base using (_,_)
open import Matrix.Base semiring using (Matrix; _≋_; I)
open import Matrix.BlockCat semiring using (vcat)
open import Matrix.QuotientDiagonal R using (diag; I-diag; I-off)
open import Matrix.Determinant R using (det; det-cong; det-row-scale; ∏)

-- Factor of row u of a selection: dₐ for a row of D, 1 for a row of G.
scale : ∀ {n k m} (d : Fin n → Carrier) (i : Fin m → Fin (n ℕ.+ k)) → Fin m → Carrier
scale {n} d i u = [ d , (λ _ → 1#) ] (splitAt n (i u))

-- The row with that factor removed.
core : ∀ {n k m} (G : Matrix k n) (i : Fin m → Fin (n ℕ.+ k)) (j : Fin m → Fin n) → Matrix m m
core {n} G i j u v = [ (λ a → I a (j v)) , (λ b → G b (j v)) ] (splitAt n (i u))

-- A minor of [diag d ; G] is (∏ scale)·(det core).
minor-factor : ∀ {n k m} (d : Fin n → Carrier) (G : Matrix k n)
  (i : Fin m → Fin (n ℕ.+ k)) (j : Fin m → Fin n) →
  det (λ u v → vcat (diag d) G (i u) (j v)) ≈ ∏ (scale d i) * det (core G i j)
minor-factor {n} {k} {m} d G i j = trans (det-cong {m} entry) (det-row-scale (scale d i) (core G i j))
  where
  go : ∀ w v → [ (λ a → diag d a v) , (λ b → G b v) ] w ≈ [ d , (λ _ → 1#) ] w * [ (λ a → I a v) , (λ b → G b v) ] w
  go (inj₁ a) v = *-comm _ _
  go (inj₂ b) v = sym (*-identityˡ _)
  entry : ∀ u v → vcat (diag d) G (i u) (j v) ≈ scale d i u * core G i j u v
  entry u v = go (splitAt n (i u)) (j v)

-- The same with G above D: [G ; diag d].
scaleᵗ : ∀ {n k m} (d : Fin n → Carrier) (i : Fin m → Fin (k ℕ.+ n)) → Fin m → Carrier
scaleᵗ {k = k} d i u = [ (λ _ → 1#) , d ] (splitAt k (i u))

coreᵗ : ∀ {n k m} (G : Matrix k n) (i : Fin m → Fin (k ℕ.+ n)) (j : Fin m → Fin n) → Matrix m m
coreᵗ {k = k} G i j u v = [ (λ b → G b (j v)) , (λ a → I a (j v)) ] (splitAt k (i u))

minor-factor-top : ∀ {n k m} (d : Fin n → Carrier) (G : Matrix k n)
  (i : Fin m → Fin (k ℕ.+ n)) (j : Fin m → Fin n) →
  det (λ u v → vcat G (diag d) (i u) (j v)) ≈ ∏ (scaleᵗ d i) * det (coreᵗ G i j)
minor-factor-top {n} {k} {m} d G i j = trans (det-cong {m} entry) (det-row-scale (scaleᵗ d i) (coreᵗ G i j))
  where
  go : ∀ w v → [ (λ b → G b v) , (λ a → diag d a v) ] w ≈ [ (λ _ → 1#) , d ] w * [ (λ b → G b v) , (λ a → I a v) ] w
  go (inj₁ b) v = sym (*-identityˡ _)
  go (inj₂ a) v = *-comm _ _
  entry : ∀ u v → vcat G (diag d) (i u) (j v) ≈ scaleᵗ d i u * coreᵗ G i j u v
  entry u v = go (splitAt k (i u)) (j v)
