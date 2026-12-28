{-# OPTIONS --safe --without-K #-}
-- Rank is invariant under multiplication by invertible matrices, over a finite field.
--
-- `LinearAlgebra.RankMono.rank-product` gives rank(M·A) ≤ rank A and `ImageCount.Product.rank-productʳ` gives
-- rank(A·B) ≤ rank A. If M has a left inverse N (N·M = I) then A = N·(M·A), so
--     `rank-left`:   rank(M·A) = rank A,
-- and if B has a right inverse B′ (B·B′ = I) then A = (A·B)·B′ gives
--     `rank-right`:  rank(A·B) = rank A.
-- No use of the transpose is needed.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.RankInvariance {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-reflexive)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-cong; dot-row; dot-col)

private
  -- Associativity and identities of `_∙_`, entrywise.
  ∙-assoc : ∀ {m n p r} (A : Matrix m n) (B : Matrix n p) (C : Matrix p r) i k →
    ((A ∙ B) ∙ C) i k ≡ (A ∙ (B ∙ C)) i k
  ∙-assoc A B C i k = Product.assoc A B i (λ j → C j k)

  ∙-idˡ : ∀ {m n} (A : Matrix m n) i k → (Id m ∙ A) i k ≡ A i k
  ∙-idˡ A i k = dot-row i (λ j → A j k)

  ∙-idʳ : ∀ {m n} (A : Matrix m n) i k → (A ∙ Id n) i k ≡ A i k
  ∙-idʳ A i k = dot-col (A i) k


-- The product respects entrywise equality in each factor.
∙-congˡ : ∀ {m n p} {A A′ : Matrix m n} (B : Matrix n p) → (∀ i j → A i j ≡ A′ i j) → ∀ i k → (A ∙ B) i k ≡ (A′ ∙ B) i k
∙-congˡ {A = A} {A′} B e i k = trans (dot-sym′ (A i) (λ j → B j k)) (trans (dot-cong (λ j → B j k) (e i)) (dot-sym′ (λ j → B j k) (A′ i)))
  where open import LinearAlgebra.RankTranspose isField inverse nontrivial using () renaming (dot-sym to dot-sym′)

∙-congʳ : ∀ {m n p} (A : Matrix m n) {B B′ : Matrix n p} → (∀ i j → B i j ≡ B′ i j) → ∀ i k → (A ∙ B) i k ≡ (A ∙ B′) i k
∙-congʳ A e i k = dot-cong (A i) (λ j → e j k)

-- If N·M = I then rank(M·A) = rank A.
rank-left : ∀ {m k n} (M : Matrix m k) (N : Matrix k m) (A : Matrix k n) →
  (∀ i j → (N ∙ M) i j ≡ Id k i j) → Solve.rank (M ∙ A) ≡ Solve.rank A
rank-left M N A NM = ≤-antisym (rank-product M A) back
  where
  A≡ : ∀ i k → A i k ≡ (N ∙ (M ∙ A)) i k
  A≡ i k = sym (trans (sym (∙-assoc N M A i k)) (trans (∙-congˡ A NM i k) (∙-idˡ A i k)))
  back : Solve.rank A ≤ Solve.rank (M ∙ A)
  back = ≤-trans′ (≤-reflexive (rank-cong A≡)) (rank-product N (M ∙ A))
    where open import Data.Nat.Properties using () renaming (≤-trans to ≤-trans′)

-- If B·B′ = I then rank(A·B) = rank A.
rank-right : ∀ {m n k} (A : Matrix m n) (B : Matrix n k) (B′ : Matrix k n) →
  (∀ i j → (B ∙ B′) i j ≡ Id n i j) → Solve.rank (A ∙ B) ≡ Solve.rank A
rank-right A B B′ BB′ = ≤-antisym (Product.rank-productʳ A B) back
  where
  A≡ : ∀ i k → A i k ≡ ((A ∙ B) ∙ B′) i k
  A≡ i k = sym (trans (∙-assoc A B B′ i k) (trans (∙-congʳ A BB′ i k) (∙-idʳ A i k)))
  back : Solve.rank A ≤ Solve.rank (A ∙ B)
  back = ≤-trans′ (≤-reflexive (rank-cong A≡)) (Product.rank-productʳ (A ∙ B) B′)
    where open import Data.Nat.Properties using () renaming (≤-trans to ≤-trans′)

-- A two-sided invertible U, V: rank(U·A·V) = rank A.
rank-sandwich : ∀ {m n} (U U′ : Matrix m m) (V V′ : Matrix n n) (A : Matrix m n) →
  (∀ i j → (U′ ∙ U) i j ≡ Id m i j) → (∀ i j → (V ∙ V′) i j ≡ Id n i j) →
  Solve.rank ((U ∙ A) ∙ V) ≡ Solve.rank A
rank-sandwich U U′ V V′ A UU VV = trans (rank-right (U ∙ A) V V′ VV) (rank-left U U′ A UU)
