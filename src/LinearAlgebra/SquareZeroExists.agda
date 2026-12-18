{-# OPTIONS --safe --without-K #-}
-- A square-zero matrix of rank L exists in dimension n = L + (L + H).
--
-- With unit-row matrices A : n × L, A i k = [i = ι k] (ι k = k in the first block), B : L × n, B k j = [κ k = j]
-- (κ k = k in the middle block), the matrix X = A·B satisfies B·A = 0 (the blocks are disjoint), hence X·X = 0, and
-- P·A = I_L = B·Q for the transposed unit-row matrices P, Q, hence rank X ≥ L; rank X ≤ rank B ≤ L (`exists`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroExists {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_; toℕ)
open import Data.Fin.Properties using (_≟_; ↑ˡ-injective; ↑ʳ-injective; toℕ-↑ˡ; toℕ-↑ʳ; toℕ<n)
open import Data.Product.Base using (_,_; _×_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; rank-cong; rank≤columns; rank-identity; rank-transpose; _ᵀ)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; zero-left; zero-right)
open import Counting.Finite using (does-⇔)
open CommutativeRing Field using (0#; 1#)

private
  Id-diag : ∀ {n} (k : Fin n) → Id n k k ≡ 1#
  Id-diag k with k ≟ k
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  Id-off : ∀ {n} {i j : Fin n} → i ≢ j → Id n i j ≡ 0#
  Id-off {i = i} {j} ne with i ≟ j
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  -- Unit rows of an injective embedding f : Fin m → Fin n.
  Id-inj : ∀ {m n} (f : Fin m → Fin n) → (∀ a b → f a ≡ f b → a ≡ b) → ∀ a b → Id n (f a) (f b) ≡ Id m a b
  Id-inj f inj a b = cong (λ t → if t then 1# else 0#) (does-⇔ (inj a b) (cong f) (f a ≟ f b) (a ≟ b))
    where open import Data.Bool.Base using (if_then_else_)

module _ (L H : ℕ) where
  n : ℕ
  n = L + (L + H)

  ι κ : Fin L → Fin n
  ι k = k ↑ˡ (L + H)
  κ k = L ↑ʳ (k ↑ˡ H)

  ι-inj : ∀ a b → ι a ≡ ι b → a ≡ b
  ι-inj a b = ↑ˡ-injective (L + H) a b

  κ-inj : ∀ a b → κ a ≡ κ b → a ≡ b
  κ-inj a b e = ↑ˡ-injective H a b (↑ʳ-injective L (a ↑ˡ H) (b ↑ˡ H) e)

  -- ι and κ have disjoint images.
  ικ : ∀ a b → ι a ≡ κ b → ⊥
  ικ a b e = NP.<-irrefl refl (NP.<-≤-trans (NP.<-≤-trans (toℕ<n a) (NP.m≤m+n L (toℕ (b ↑ˡ H))))
    (NP.≤-reflexive (trans (sym (toℕ-↑ʳ L (b ↑ˡ H))) (trans (cong toℕ (sym e)) (toℕ-↑ˡ a (L + H))))))

  A : Matrix n L
  A i k = Id n i (ι k)
  B : Matrix L n
  B k j = Id n (κ k) j
  P : Matrix L n
  P k i = Id n (ι k) i
  Q : Matrix n L
  Q j k = Id n j (κ k)

  BA : ∀ k k′ → (B ∙ A) k k′ ≡ 0#
  BA k k′ = trans (dot-row (κ k) (λ i → A i k′)) (Id-off (λ e → ικ k′ k (sym e)))

  PA : P ∙ A ≈ Id L
  PA k k′ = trans (dot-row (ι k) (λ i → A i k′)) (Id-inj ι ι-inj k k′)

  BQ : B ∙ Q ≈ Id L
  BQ k k′ = trans (dot-row (κ k) (λ i → Q i k′)) (Id-inj κ κ-inj k k′)

  X : Matrix n n
  X = A ∙ B

  X-square-zero : ∀ i j → (X ∙ X) i j ≡ 0#
  X-square-zero i j = trans (≈-trans (∙-assoc A B (A ∙ B)) (∙-congʳ A (≈-sym (∙-assoc B A B))) i j)
    (zero-right A {B = (B ∙ A) ∙ B} (zero-left {A = B ∙ A} B BA) i j)

  rank-≤ : Solve.rank X ≤ L
  rank-≤ = NP.≤-trans (rank-product A B) (rank≤rows B)

  PXQ : P ∙ (X ∙ Q) ≈ Id L
  PXQ = ≈-trans (∙-congʳ P (∙-assoc A B Q))
    (≈-trans (≈-sym (∙-assoc P A (B ∙ Q))) (≈-trans (∙-congˡ (B ∙ Q) PA) (≈-trans (∙-congʳ (Id L) BQ) (Id-left (Id L)))))

  rank-≥ : L ≤ Solve.rank X
  rank-≥ = NP.≤-trans (NP.≤-reflexive (sym (rank-identity L)))
    (NP.≤-trans (NP.≤-reflexive (rank-cong (≈-sym PXQ))) (NP.≤-trans (rank-product P (X ∙ Q)) (Product.rank-productʳ X Q)))

  X-rank : Solve.rank X ≡ L
  X-rank = NP.≤-antisym rank-≤ rank-≥
