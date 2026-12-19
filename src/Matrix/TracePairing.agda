{-# OPTIONS --safe --without-K #-}
-- The trace pairing ⟨A, B⟩ = tr (A · B) on matrices: a symmetric, associative, nondegenerate bilinear form.
--
--   `⟨⟩-sym`      ⟨A, B⟩ ≈ ⟨B, A⟩                      (`Matrix.Trace.tr-cyclic`, valid for rectangular factors)
--   `⟨⟩-assoc`    ⟨A · B, C⟩ ≈ ⟨A, B · C⟩              (associativity of the product: the Frobenius condition)
--   `unit`        the matrix with 1 at (i, j) and 0 elsewhere
--   `⟨⟩-unit`     ⟨A, unit j i⟩ ≈ A i j                 (the pairing reads off entries)
--   `nondegenerate`  if ⟨A, B⟩ ≈ 0 for every B then A ≋ O
--
-- This is a Frobenius form in the usual sense: a bilinear form on an algebra satisfying ⟨xy, z⟩ = ⟨x, yz⟩ and
-- nondegenerate. It is the form behind the self-duality of matrix objects, and it is the ATG example to point at
-- when a Frobenius structure is wanted — a nondegenerate pairing alone, such as the jet pairing of
-- `Arithmetic.MultiplicityBoxDuality`, is a dual pair and not a Frobenius algebra, because it carries no
-- multiplication compatible with the form.
--
-- Everything holds over a commutative semiring: no negation, no determinants, no finiteness beyond the index types.
-- Source: Lam, *A First Course in Noncommutative Rings*, §16 (Frobenius algebras and their associative forms);
-- Mathlib's counterpart of the computation is `Matrix.trace_mul_comm` together with `Matrix.stdBasisMatrix`.
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.TracePairing {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
open import Matrix.Trace R using (tr; tr-cong; tr-cyclic)

⟨_,_⟩ : ∀ {m n} → Matrix m n → Matrix n m → Carrier
⟨ A , B ⟩ = tr (A · B)

⟨⟩-sym : ∀ {m n} (A : Matrix m n) (B : Matrix n m) → ⟨ A , B ⟩ ≈ ⟨ B , A ⟩
⟨⟩-sym = tr-cyclic

⟨⟩-assoc : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) (C : Matrix p m) →
  ⟨ A · B , C ⟩ ≈ ⟨ A , B · C ⟩
⟨⟩-assoc A B C = tr-cong (·-assoc A B C)

-- The matrix with 1 at (i , j).
unit : ∀ {m n} → Fin m → Fin n → Matrix m n
unit i j k l = I k i * I j l

⟨⟩-unit : ∀ {m n} (A : Matrix m n) (i : Fin m) (j : Fin n) → ⟨ A , unit j i ⟩ ≈ A i j
⟨⟩-unit {m} {n} A i j = begin
  sum {m} (λ k → sum {n} (λ l → A k l * (I l j * I i k)))
    ≈⟨ sum-cong-≋ {m} (λ k → sum-cong-≋ {n} (λ l → sym (*-assoc (A k l) (I l j) (I i k)))) ⟩
  sum {m} (λ k → sum {n} (λ l → (A k l * I l j) * I i k))
    ≈⟨ sum-cong-≋ {m} (λ k → sym (*-distribʳ-sum {n} (I i k) (λ l → A k l * I l j))) ⟩
  sum {m} (λ k → sum {n} (λ l → A k l * I l j) * I i k)
    ≈⟨ sum-cong-≋ {m} (λ k → *-congʳ (delta-right j (A k))) ⟩
  sum {m} (λ k → A k j * I i k)
    ≈⟨ sum-cong-≋ {m} (λ k → *-comm (A k j) (I i k)) ⟩
  sum {m} (λ k → I i k * A k j)
    ≈⟨ delta-left i (λ k → A k j) ⟩
  A i j  ∎

nondegenerate : ∀ {m n} (A : Matrix m n) → (∀ B → ⟨ A , B ⟩ ≈ 0#) → A ≋ O
nondegenerate A h i j = trans (sym (⟨⟩-unit A i j)) (h (unit j i))
