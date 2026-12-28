{-# OPTIONS --safe --without-K #-}
-- The Kronecker product of invertible matrices is invertible, and of equivalent matrices equivalent.
--
-- (U ⊗ U′)·(V ⊗ V′) = (U·V) ⊗ (U′·V′) (`Matrix.Kronecker.mixed-product`) and I ⊗ I = I, so U⁻¹ ⊗ U′⁻¹ inverts U ⊗ U′
-- (`kron-invertible`). If U·A·V = A′ and U′·B·V′ = B′ then (U ⊗ U′)·(A ⊗ B)·(V ⊗ V′) = A′ ⊗ B′ (`kron-equivalent`).
-- Reference: R. Horn and C. Johnson, Topics in Matrix Analysis, Cambridge Univ. Press 1991, Lemma 4.2.10.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.KroneckerEquivalence {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; commutativeSemiring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; I)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; mixed-product; identity; ⊗-cong)
open import Matrix.Equivalence R using (Equivalent; Invertible; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Data.Nat.Base as ℕ using (ℕ)

kron-invertible : ∀ {m p} {U : Matrix m m} {V : Matrix p p} → Invertible U → Invertible V → Invertible (U ⊗ V)
kron-invertible {m} {p} {U = U} {V} u v = record
  { inverse = inverse u ⊗ inverse v
  ; left = ≋-trans (mixed-product (inverse u) (inverse v) U V) (≋-trans (⊗-cong (left u) (left v)) (identity {m} {p}))
  ; right = ≋-trans (mixed-product U V (inverse u) (inverse v)) (≋-trans (⊗-cong (right u) (right v)) (identity {m} {p}))
  }

kron-equivalent : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → Equivalent A A′ → Equivalent B B′ →
  Equivalent (A ⊗ B) (A′ ⊗ B′)
kron-equivalent {A = A} {A′} {B} {B′} ea eb = record
  { left-factor = left-factor ea ⊗ left-factor eb
  ; right-factor = right-factor ea ⊗ right-factor eb
  ; left-invertible = kron-invertible (left-invertible ea) (left-invertible eb)
  ; right-invertible = kron-invertible (right-invertible ea) (right-invertible eb)
  ; certificate = ≋-trans {A = ((left-factor ea ⊗ left-factor eb) · (A ⊗ B)) · (right-factor ea ⊗ right-factor eb)}
      {B = ((left-factor ea · A) ⊗ (left-factor eb · B)) · (right-factor ea ⊗ right-factor eb)} {C = A′ ⊗ B′}
      (·-cong {A = (left-factor ea ⊗ left-factor eb) · (A ⊗ B)} {A′ = (left-factor ea · A) ⊗ (left-factor eb · B)}
        {B = right-factor ea ⊗ right-factor eb} {B′ = right-factor ea ⊗ right-factor eb}
        (mixed-product (left-factor ea) (left-factor eb) A B) (≋-refl {A = right-factor ea ⊗ right-factor eb}))
      (≋-trans {A = ((left-factor ea · A) ⊗ (left-factor eb · B)) · (right-factor ea ⊗ right-factor eb)}
        {B = ((left-factor ea · A) · right-factor ea) ⊗ ((left-factor eb · B) · right-factor eb)} {C = A′ ⊗ B′}
        (mixed-product (left-factor ea · A) (left-factor eb · B) (right-factor ea) (right-factor eb))
        (⊗-cong (certificate ea) (certificate eb)))
  }
