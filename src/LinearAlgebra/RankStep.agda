{-# OPTIONS --safe --without-K #-}
-- Appending one row changes rank by zero or one.
--
-- Over a finite field, for A : m × n and a row r, write [A; r] for A with r appended (`RankSubspace.stackM`).
--   `step-same`: if r is a combination of the rows of A, rank [A; r] = rank A;
--   `step-up`: otherwise rank [A; r] = rank A + 1.
-- With `ImageCount.image-count` (the row space of A has q^rank A elements) this gives the recursion for the number
-- of m × n matrices of rank R: N(m+1, R) = q^R N(m, R) + (qⁿ − q^{R−1}) N(m, R−1) (atg_11 §6; counting over matrix
-- enumerations is not formalized here).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankStep {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤∧≢⇒<; +-comm; ≤-reflexive; +-cancelʳ-≤; +-monoʳ-≤)
open import Data.Product.Base using (proj₁)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import Function.Bundles using (module Equivalence)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; rank-equality⇔factors; stack-kernel)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-stack)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank≤columns; rank-transpose; _ᵀ)

-- A single row as a 1 × n matrix.
row : ∀ {n} → Row n → Matrix 1 n
row r _ = r

private
  rank-row : ∀ {n} (r : Row n) → Solve.rank (row r) ≤ 1
  rank-row r = ≤-trans (≤-reflexive (sym (rank-transpose (row r)))) (rank≤columns (row r ᵀ))

  inclusion : ∀ {m n} (A : Matrix m n) (r : Row n) → Solve.rank A ≤ Solve.rank (stackM A (row r))
  inclusion A r = +-cancelʳ-≤ (Solve.nullity (stackM A (row r))) (Solve.rank A) (Solve.rank (stackM A (row r)))
    (≤-trans (+-monoʳ-≤ (Solve.rank A)
      (nullity-mono (stackM A (row r)) A (λ v k → proj₁ (Equivalence.to (stack-kernel A (row r) v) k))))
      (≤-reflexive (trans (Solve.rank-nullity A) (sym (Solve.rank-nullity (stackM A (row r)))))))

step-same : ∀ {m n} (A : Matrix m n) (r : Row n) → Factors (row r) A → Solve.rank (stackM A (row r)) ≡ Solve.rank A
step-same A r f = Equivalence.from (rank-equality⇔factors A (row r)) f

step-up : ∀ {m n} (A : Matrix m n) (r : Row n) → ¬ Factors (row r) A → Solve.rank (stackM A (row r)) ≡ suc (Solve.rank A)
step-up A r nf = ≤-antisym upper lower
  where
  upper : Solve.rank (stackM A (row r)) ≤ suc (Solve.rank A)
  upper = ≤-trans (rank-stack A (row r)) (≤-trans (Data.Nat.Properties.+-monoʳ-≤ (Solve.rank A) (rank-row r)) (≤-reflexive (+-comm (Solve.rank A) 1)))
  lower : suc (Solve.rank A) ≤ Solve.rank (stackM A (row r))
  lower = ≤∧≢⇒< (inclusion A r) (λ e → nf (Equivalence.to (rank-equality⇔factors A (row r)) (sym e)))
