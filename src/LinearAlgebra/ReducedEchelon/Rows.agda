{-# OPTIONS --safe --without-K #-}
-- Right inverse and rank of a reduced echelon matrix.
--
-- The pivot columns of E : RREF n k form an identity block (`ReducedEchelon.unit`), so S_E j l = [j = pivot l] satisfies
-- E·S_E = I_k (`E-SE`) and rank (row E) = k (`rank-row`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ReducedEchelon.Rows {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-col; rank-identity; rank-cong)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-sym)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; row; pivot-column; unit)

SE : ∀ {n k} → RREF n k → Matrix n k
SE {n} E j l = Id n j (pivot-column E l)

E-SE : ∀ {n k} (E : RREF n k) → row E ∙ SE E ≈ Id k
E-SE {n} {k} E i l = trans (dot-col (row E i) (pivot-column E l))
  (trans (sym (dot-col (λ l′ → row E i (pivot-column E l′)) l)) (unit E i (λ l′ → Id k l′ l)))

rank-row : ∀ {n k} (E : RREF n k) → Solve.rank (row E) ≡ k
rank-row {n} {k} E = NP.≤-antisym (rank≤rows (row E))
  (NP.≤-trans (NP.≤-reflexive (sym (rank-identity k))) (NP.≤-trans (NP.≤-reflexive (rank-cong (≈-sym (E-SE E)))) (Product.rank-productʳ (row E) (SE E))))
