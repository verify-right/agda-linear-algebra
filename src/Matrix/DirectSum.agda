{-# OPTIONS --safe --without-K #-}
-- Equivalences of direct sums of rectangular matrices.
--
-- dsum A B = [[A, 0], [0, B]] : (m + p) × (n + q) for A : m × n and B : p × q, the sum of
-- `Matrix.BlockSum`. With the block-diagonal factors of
-- `Matrix.BlockDiagonal` (square P, Q):
--   bd P Q · dsum A B ≋ dsum (P·A) (Q·B)      (`bd-dsum`)
--   dsum A B · bd P Q ≋ dsum (A·P) (B·Q)      (`dsum-bd`)
-- hence equivalent summands give equivalent direct sums (`dsum-equivalent`). `Matrix.BlockDiagonal.bd` is the case of
-- square blocks.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.DirectSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (0#; semiring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-trans; ·-cong)
open import Matrix.BlockDiagonal R using (bd; bd-invertible)
open import Matrix.BlockSum semiring using (_⊕_; ⊕-cong; ⊕-·)
open import Matrix.Equivalence R using (Equivalent; certificate)
open Equivalent
open import Data.Nat.Base as ℕ using (ℕ)

Zm : ∀ {m n} → Matrix m n
Zm _ _ = 0#

dsum : ∀ {m n p q} → Matrix m n → Matrix p q → Matrix (m ℕ.+ p) (n ℕ.+ q)
dsum = _⊕_

dsum-cong : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → A ≋ A′ → B ≋ B′ → dsum A B ≋ dsum A′ B′
dsum-cong = ⊕-cong

bd-dsum : ∀ {m n p q} (P : Matrix m m) (Q : Matrix p p) (A : Matrix m n) (B : Matrix p q) →
  (bd P Q · dsum A B) ≋ dsum (P · A) (Q · B)
bd-dsum = ⊕-·

dsum-bd : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) (P : Matrix n n) (Q : Matrix q q) →
  (dsum A B · bd P Q) ≋ dsum (A · P) (B · Q)
dsum-bd = ⊕-·

dsum-equivalent : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → Equivalent A A′ → Equivalent B B′ →
  Equivalent (dsum A B) (dsum A′ B′)
dsum-equivalent {A = A} {A′} {B} {B′} ea eb = record
  { left-factor = U
  ; right-factor = V
  ; left-invertible = bd-invertible (left-invertible ea) (left-invertible eb)
  ; right-invertible = bd-invertible (right-invertible ea) (right-invertible eb)
  ; certificate = ≋-trans {A = (U · dsum A B) · V} {B = dsum (left-factor ea · A) (left-factor eb · B) · V} {C = dsum A′ B′}
      (·-cong {A = U · dsum A B} {A′ = dsum (left-factor ea · A) (left-factor eb · B)} {B = V} {B′ = V}
        (bd-dsum (left-factor ea) (left-factor eb) A B) (≋-refl {A = V}))
      (≋-trans {A = dsum (left-factor ea · A) (left-factor eb · B) · V}
        {B = dsum ((left-factor ea · A) · right-factor ea) ((left-factor eb · B) · right-factor eb)} {C = dsum A′ B′}
        (dsum-bd (left-factor ea · A) (left-factor eb · B) (right-factor ea) (right-factor eb))
        (dsum-cong (Equivalent.certificate ea) (Equivalent.certificate eb)))
  }
  where
  U = bd (left-factor ea) (left-factor eb)
  V = bd (right-factor ea) (right-factor eb)
