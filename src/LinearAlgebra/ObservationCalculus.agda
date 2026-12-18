{-# OPTIONS --safe --without-K #-}
-- Laws of linear observations over 𝔽_q in rank form.
--
-- An observation of x ∈ 𝔽_qⁿ is a matrix A with n columns; `stackM A B` observes both. The conditional information
-- H(A | B) = rank [A;B] − rank B counts q-ary symbols (`ConditionalInformation.observation-count`). Stated additively:
--   * determinacy: H(A|B) = 0 iff A = F·B                         (`determined`, = `RankRelative.rel-zero`);
--   * data processing: if A′ = F·A then H(A′|B) ≤ H(A|B)          (`data-processing`);
--   * conditioning does not increase: H(A|C,B) ≤ H(A|B)            (`conditioning`, from submodularity).
-- These are the polymatroid laws of representable matroids (standard); no new rank theory is developed.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ObservationCalculus {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor-kernel)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; stack-kernel)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (submodular)
open import LinearAlgebra.RankRelative isField inverse nontrivial using () renaming (rel-zero to determined) public

private
  -- A smaller kernel means a larger rank.
  rank-mono : ∀ {a b n} (X : Matrix a n) (Y : Matrix b n) → (∀ v → Kernel Y v → Kernel X v) → Solve.rank X ≤ Solve.rank Y
  rank-mono X Y inc = NP.+-cancelʳ-≤ (Solve.nullity X) _ _
    (NP.≤-trans (NP.≤-reflexive (trans (Solve.rank-nullity X) (sym (Solve.rank-nullity Y))))
      (NP.+-monoʳ-≤ (Solve.rank Y) (nullity-mono Y X inc)))

data-processing : ∀ {a a′ b n} (A′ : Matrix a′ n) (A : Matrix a n) (B : Matrix b n) → Factors A′ A →
  Solve.rank (stackM A′ B) ≤ Solve.rank (stackM A B)
data-processing A′ A B fac = rank-mono (stackM A′ B) (stackM A B) λ v k →
  let ka , kb = Equivalence.to (stack-kernel A B v) k
  in Equivalence.from (stack-kernel A′ B v) (factor-kernel A A′ fac v ka , kb)

conditioning : ∀ {a c b n} (A : Matrix a n) (C : Matrix c n) (B : Matrix b n) →
  Solve.rank (stackM (stackM A C) B) + Solve.rank B ≤ Solve.rank (stackM A B) + Solve.rank (stackM C B)
conditioning {n = n} A C B = NP.+-cancelʳ-≤ (Solve.nullity (stackM A B) + Solve.nullity (stackM C B)) _ _
  (NP.≤-trans (NP.+-monoʳ-≤ (r₁ + r₂) (submodular A C B))
    (NP.≤-reflexive (trans (middle r₁ r₂ ν₁ ν₂) (trans (cong₂ _+_ (Solve.rank-nullity (stackM (stackM A C) B)) (Solve.rank-nullity B))
      (trans (sym (cong₂ _+_ (Solve.rank-nullity (stackM A B)) (Solve.rank-nullity (stackM C B))))
        (middle (Solve.rank (stackM A B)) (Solve.nullity (stackM A B)) (Solve.rank (stackM C B)) (Solve.nullity (stackM C B))))))))
  where
  r₁ = Solve.rank (stackM (stackM A C) B)
  r₂ = Solve.rank B
  ν₁ = Solve.nullity (stackM (stackM A C) B)
  ν₂ = Solve.nullity B
  middle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  middle = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl
