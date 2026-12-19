{-# OPTIONS --safe --without-K #-}
-- Entries of the identity matrix `Matrix.Base.I` over a semiring: diagonal, off-diagonal, and on block indices
-- `combine i a` of Fin (m·N). Used to expand the identity block by block.
open import Algebra.Bundles using (Semiring)
module Matrix.IdentityBlocks {c ℓ} (S : Semiring c ℓ) where

open Semiring S using (Carrier; _≈_; 0#; 1#; refl; sym; trans)
open import Matrix.Base S using (I)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; combine; _↑ˡ_; _↑ʳ_)
open import Relation.Nullary using (¬_; contradiction)
import Relation.Binary.PropositionalEquality as PE

I-same : ∀ {n} (i : Fin n) → I i i ≈ 1#
I-same zero = refl
I-same (suc i) = I-same i

I-off : ∀ {n} (i j : Fin n) → ¬ (i PE.≡ j) → I i j ≈ 0#
I-off zero zero ne = contradiction PE.refl ne
I-off zero (suc j) ne = refl
I-off (suc i) zero ne = refl
I-off (suc i) (suc j) ne = I-off i j (λ e → ne (PE.cong suc e))

I-ll : ∀ {k} r (a b : Fin k) → I {k ℕ.+ r} (a ↑ˡ r) (b ↑ˡ r) ≈ I a b
I-ll r zero zero = refl
I-ll r zero (suc b) = refl
I-ll r (suc a) zero = refl
I-ll r (suc a) (suc b) = I-ll r a b

I-rr : ∀ k {r} (x y : Fin r) → I {k ℕ.+ r} (k ↑ʳ x) (k ↑ʳ y) ≈ I x y
I-rr ℕ.zero x y = refl
I-rr (ℕ.suc k) x y = I-rr k x y

I-lr : ∀ {k} r (a : Fin k) (y : Fin r) → I {k ℕ.+ r} (a ↑ˡ r) (k ↑ʳ y) ≈ 0#
I-lr r zero y = refl
I-lr r (suc a) y = I-lr r a y

I-rl : ∀ {k} r (a : Fin k) (y : Fin r) → I {k ℕ.+ r} (k ↑ʳ y) (a ↑ˡ r) ≈ 0#
I-rl r zero y = refl
I-rl r (suc a) y = I-rl r a y
