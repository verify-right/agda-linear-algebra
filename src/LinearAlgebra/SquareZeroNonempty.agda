{-# OPTIONS --safe --without-K #-}
-- The set S of square-zero matrices of rank L is nonempty when 2L ≤ M, so uniform sampling on S is defined (atg_11 §6).
--
-- `SquareZeroExists.exists` gives a witness in dimension L + (L + H); `sizeS-pos` turns any witness in dimension
-- m + 1 into #S > 0. With M = m + 1 = 2L + H the random-kernel bound then reads Pr[bad] = #bad / #S ≤ Σ… · κ / (q^M − 1).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroNonempty {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Nullary using (does; yes; no; Dec)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; space)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat; mat; unmat; mat-unmat)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ∙-congˡ; ∙-congʳ)
open import LinearAlgebra.SquareZero isField inverse nontrivial using (SZ; SZ?)
open import LinearAlgebra.SquareZeroExists isField inverse nontrivial using (n; X; X-square-zero; X-rank)
open import LinearAlgebra.SquareZeroKernelBound isField inverse nontrivial using (Mats; sizeS)
open import Counting.Finite using (indicator)
open import Probability.FixedWeight using (total)
open import Probability.Finite using (total-mono)
import Probability.Finite as PF

-- A square-zero matrix of rank L in dimension L + (L + H).
exists : ∀ L H → ∃ λ (Y : Mat (n L H)) → SZ L Y
exists L H = unmat (X L H) , sz , rk
  where
  e : mat (unmat (X L H)) ≈ X L H
  e = mat-unmat (X L H)
  sz : ∀ i j → (mat (unmat (X L H)) ∙ mat (unmat (X L H))) i j ≡ _
  sz i j = trans (≈-trans (∙-congˡ _ e) (∙-congʳ (X L H) e) i j) (X-square-zero L H i j)
  rk : Solve.rank (mat (unmat (X L H))) ≡ L
  rk = trans (rank-cong e) (X-rank L H)

private
  ind-true : ∀ {A : Set} (d : Dec A) → A → indicator (does d) ≡ 1
  ind-true (yes _) _ = refl
  ind-true (no ¬a) a = Data.Empty.⊥-elim (¬a a)
    where import Data.Empty

-- #S > 0 as soon as one square-zero matrix of rank L exists in dimension m + 1.
sizeS-pos : ∀ m L → (∃ λ (Y : Mat (suc m)) → SZ L Y) → 0 < sizeS m L
sizeS-pos m L (Y , szY) = NP.≤-trans (NP.≤-reflexive (sym one))
  (NP.≤-trans (NP.≤-reflexive (sym (PF.Finite.pick FM g (λ e → cong g e) Y))) (total-mono le (Mats m)))
  where
  FM = PF.vectors≡ (space (suc m)) (suc m)
  g : Mat (suc m) → ℕ
  g Z = indicator (does (SZ? L Z))
  one : g Y ≡ 1
  one = ind-true (SZ? L Y) szY
  le : ∀ Z → (if does (PF.Finite._≟_ FM Y Z) then g Z else 0) ≤ g Z
  le Z with does (PF.Finite._≟_ FM Y Z)
  ... | true = NP.≤-refl
  ... | false = Data.Nat.Base.z≤n
