{-# OPTIONS --safe --without-K #-}
-- The trace of a square matrix, and cyclicity.
--
--     tr M = Σ_i M i i
--     tr (A · B) = tr (B · A)                      for A : m × n and B : n × m         (`tr-cyclic`)
--     tr (A ᵀ) = tr A                                                                  (`tr-transpose`)
--     tr (A · B · C) = tr (B · C · A)                                                   (`tr-rotate`)
--
-- Cyclicity holds for rectangular factors: the two products have different sizes, m × m and n × n, and still the same
-- trace. The proof is the double-sum exchange `∑-comm` together with commutativity of the coefficients, so a
-- commutative semiring is enough — no negation, no determinant theory.
--
-- In a symmetric monoidal category with duals, cyclicity is the standard property of the categorical trace, proved by
-- sliding a morphism around a bent string (M. Shulman, "A practical type theory for symmetric monoidal categories",
-- arXiv:1911.00818v2, §7.2, where it is a two-line calculation in the paper's notation). Matrices over a commutative
-- semiring form such a category, with every object self-dual; the proof below is the elementary one for that model and
-- does not assume any categorical machinery.
-- Mathlib counterpart: `Matrix.trace_mul_comm` (Mathlib/LinearAlgebra/Matrix/Trace.lean).
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.Trace {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; _ᵀ; sum; sum-cong-≋; ∑-comm; ·-assoc; ≋-sym)

tr : ∀ {n} → Matrix n n → Carrier
tr M = sum (λ i → M i i)

tr-cong : ∀ {n} {A B : Matrix n n} → A ≋ B → tr A ≈ tr B
tr-cong {n} e = sum-cong-≋ {n} (λ i → e i i)

tr-transpose : ∀ {n} (A : Matrix n n) → tr (A ᵀ) ≈ tr A
tr-transpose A = refl

-- The trace does not see the order of a product, even when the factors are rectangular.
tr-cyclic : ∀ {m n} (A : Matrix m n) (B : Matrix n m) → tr (A · B) ≈ tr (B · A)
tr-cyclic {m} {n} A B = begin
  sum {m} (λ i → sum {n} (λ l → A i l * B l i))   ≈⟨ ∑-comm (λ i l → A i l * B l i) ⟩
  sum {n} (λ l → sum {m} (λ i → A i l * B l i))   ≈⟨ sum-cong-≋ {n} (λ l → sum-cong-≋ {m} (λ i → *-comm (A i l) (B l i))) ⟩
  sum {n} (λ l → sum {m} (λ i → B l i * A i l))   ∎

-- Rotating a triple product.
tr-rotate : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) (C : Matrix p m) → tr (A · B · C) ≈ tr (B · C · A)
tr-rotate A B C = trans (tr-cyclic (A · B) C)
  (trans (tr-cong (≋-sym (·-assoc C A B)))
    (trans (tr-cyclic (C · A) B) (tr-cong (≋-sym (·-assoc B C A)))))
