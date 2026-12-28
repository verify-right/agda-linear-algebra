{-# OPTIONS --safe --without-K #-}
-- Bounded sums over ℕ (`Polynomial.BoundedSum.sumN`) agree with sums over Fin n (`Matrix.Base.sum`).
open import Algebra.Bundles using (CommutativeRing)
module Finite.BoundedSumFin {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _+_; _≈_; refl; trans; +-cong; +-assoc; +-identityˡ; +-identityʳ; semiring)
open import Polynomial.BoundedSum R using (sumN; sumN-head)
open import Matrix.Base semiring using (sum)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)

sumN-fin : ∀ n (f : ℕ → Carrier) → sumN n f ≈ sum {n} (λ i → f (toℕ i))
sumN-fin zero f = refl
sumN-fin (suc n) f = trans (sumN-head n f) (+-cong refl (sumN-fin n (λ i → f (suc i))))
