{-# OPTIONS --safe --without-K #-}
-- Rank corollaries of the Kronecker defect certificates over a finite field 𝔽_q.
--
--   rank-⊗-sub≤   rank (A−A′) ≤ r → rank (B−B′) ≤ s → rank (A⊗B − A′⊗B′) ≤ r·q + n·s
--   rank-⨂-sub≤   the same for ⨂ᵢ, with the `PiKronecker.budget`
--   rank-⊗≤       rank (A ⊗ B) ≤ rank A · rank B  (from `LinearAlgebra.KroneckerRank`)
--
-- The first two follow from `defect-⊗`, `defect-⨂` and the bridges
-- `defect⇒rank≤`, `rank≤⇒defect` of `Matrix.RankDefect.Rank`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Matrix.RankDefect.KroneckerRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (_≤_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Base as Fin
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Matrix; module Solve)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) using () renaming (_⊗_ to _⊗ᴹ_)
open import Matrix.RankDefect.Core Field using (_⊟_)
open import Matrix.RankDefect.Rank isField inverse nontrivial using (defect⇒rank≤; rank≤⇒defect)
open import Matrix.RankDefect.Kronecker Field using (defect-⊗)
open import Matrix.RankDefect.PiKronecker Field using (⨂; budget; prodℕ; defect-⨂)
import LinearAlgebra.KroneckerRank isField inverse nontrivial as KR
open import Relation.Binary.PropositionalEquality using (sym)

rank-⊗-sub≤ : ∀ {m n p q′ r s} {A A′ : Matrix m n} {B B′ : Matrix p q′}
  → Solve.rank (A ⊟ A′) ≤ r → Solve.rank (B ⊟ B′) ≤ s
  → Solve.rank ((A ⊗ᴹ B) ⊟ (A′ ⊗ᴹ B′)) ≤ r ℕ.* q′ ℕ.+ n ℕ.* s
rank-⊗-sub≤ {A = A} {A′} {B} {B′} a b =
  defect⇒rank≤ {A = A ⊗ᴹ B} {A′ ⊗ᴹ B′} (defect-⊗ (rank≤⇒defect {A = A} {A′} a) (rank≤⇒defect {A = B} {B′} b))

rank-⨂-sub≤ : ∀ k {m n r : Fin.Fin k → ℕ} {A A′ : ∀ i → Matrix (m i) (n i)}
  → (∀ i → Solve.rank (A i ⊟ A′ i) ≤ r i)
  → Solve.rank (⨂ k A ⊟ ⨂ k A′) ≤ budget k n r
rank-⨂-sub≤ k {A = A} {A′} d =
  defect⇒rank≤ {A = ⨂ k A} {⨂ k A′} (defect-⨂ k (λ i → rank≤⇒defect {A = A i} {A′ i} (d i)))

rank-⊗≤ : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′)
  → Solve.rank (A ⊗ᴹ B) ≤ Solve.rank A ℕ.* Solve.rank B
rank-⊗≤ A B = ≤-reflexive (KR.kronecker-rank A B)
