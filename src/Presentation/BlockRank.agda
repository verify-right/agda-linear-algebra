{-# OPTIONS --safe --without-K #-}
-- Rank of a block-triangular matrix: rank P + rank R ≤ rank [R₀; P Q], where R₀ = [0 R].
--
-- Rows [0 R] (m₂ × (n₁+n₂)) impose R; rows [P Q] (m₁ × (n₁+n₂)) restrict to the kernel of [0 R].
-- By `Presentation.KernelRestriction.rank-stack`,
--     rank [[0 R]; [P Q]] = rank [0 R] + rank ([P Q]·K),    K = kernel generators of [0 R].
-- (i)  R = [0 R]·E₂ with E₂ the embedding of the last n₂ coordinates, so rank R ≤ rank [0 R].
-- (ii) The vectors (e,0) lie in ker [0 R], so E₁ = K·C for C = Coord·E₁, hence
--      P = [P Q]·E₁ = ([P Q]·K)·C and rank P ≤ rank ([P Q]·K).
-- This is the finite case of "the block diagonal of a filtration-stable map has rank at most the map"
-- (Alpöge, `RationalAbc/LocalEstimate/BlockDiagonal.lean`, `operatorRank_blockDiagonal_le`), for a
-- two-step split filtration; more steps follow by induction on the grade.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.BlockRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _+_)
open import Data.Nat.Properties using (+-mono-≤; ≤-trans; ≤-reflexive; +-comm)
open import Data.Fin.Base using (splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_])
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; generators-span)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-col; rank-cong)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congʳ)
open import Matrix.Concat using (vcat; hcat)
open import Presentation.Join isField inverse nontrivial using (dot-cat)
open import Presentation.KernelRestriction isField inverse nontrivial using (rank-stack)
import Presentation.Image isField inverse nontrivial as Image
open CommutativeRing Field using (0#; +-identityˡ; +-identityʳ) renaming (_+_ to _⊞_)

module _ {m₁ m₂ n₁ n₂ : ℕ} (P : Matrix m₁ n₁) (Q : Matrix m₁ n₂) (R : Matrix m₂ n₂) where

  private
    Z : Matrix m₂ n₁
    Z _ _ = 0#
    R₀ : Matrix m₂ (n₁ + n₂)
    R₀ = hcat Z R
    S : Matrix m₁ (n₁ + n₂)
    S = hcat P Q
    KR = K R₀
    SK = S ∙ KR

    -- embeddings of the first / last coordinates
    E₁ : Matrix (n₁ + n₂) n₁
    E₁ i j = [ (λ x → Id n₁ x j) , (λ _ → 0#) ] (splitAt n₁ i)
    E₂ : Matrix (n₁ + n₂) n₂
    E₂ i j = [ (λ _ → 0#) , (λ y → Id n₂ y j) ] (splitAt n₁ i)

    E₁-left : ∀ x j → E₁ (x ↑ˡ n₂) j ≡ Id n₁ x j
    E₁-left x j = cong (λ t → [ (λ x′ → Id n₁ x′ j) , (λ _ → 0#) ] t) (splitAt-↑ˡ n₁ x n₂)
    E₁-right : ∀ y j → E₁ (n₁ ↑ʳ y) j ≡ 0#
    E₁-right y j = cong (λ t → [ (λ x′ → Id n₁ x′ j) , (λ _ → 0#) ] t) (splitAt-↑ʳ n₁ n₂ y)
    E₂-left : ∀ x j → E₂ (x ↑ˡ n₂) j ≡ 0#
    E₂-left x j = cong (λ t → [ (λ _ → 0#) , (λ y′ → Id n₂ y′ j) ] t) (splitAt-↑ˡ n₁ x n₂)
    E₂-right : ∀ y j → E₂ (n₁ ↑ʳ y) j ≡ Id n₂ y j
    E₂-right y j = cong (λ t → [ (λ _ → 0#) , (λ y′ → Id n₂ y′ j) ] t) (splitAt-↑ʳ n₁ n₂ y)

    zero-dot : ∀ {n} (r : Fin n → Fin q) (y : Fin n → Fin q) → (∀ j → y j ≡ 0#) → dot r y ≡ 0#
    zero-dot r y z = trans (dot-cong r z) (Image.dot-zeroVec r)

    -- [A B]·E₁ and [A B]·E₂ for a column-concatenated matrix.
    cat-E₁ : ∀ {m} (A : Matrix m n₁) (B : Matrix m n₂) i j → (hcat A B ∙ E₁) i j ≡ A i j
    cat-E₁ A B i j = trans (dot-cat A B i (λ l → E₁ l j))
      (trans (cong₂ _⊞_ (trans (dot-cong (A i) (λ x → E₁-left x j)) (dot-col (A i) j))
                        (zero-dot (B i) _ (λ y → E₁-right y j)))
        (+-identityʳ _))
    cat-E₂ : ∀ {m} (A : Matrix m n₁) (B : Matrix m n₂) i j → (hcat A B ∙ E₂) i j ≡ B i j
    cat-E₂ A B i j = trans (dot-cat A B i (λ l → E₂ l j))
      (trans (cong₂ _⊞_ (zero-dot (A i) _ (λ x → E₂-left x j))
                        (trans (dot-cong (B i) (λ y → E₂-right y j)) (dot-col (B i) j)))
        (+-identityˡ _))

    -- (i) rank R ≤ rank [0 R]
    rank-R : Solve.rank R ≤ Solve.rank R₀
    rank-R = ≤-trans (≤-reflexive (rank-cong (λ i j → sym (cat-E₂ Z R i j)))) (Product.rank-productʳ R₀ E₂)

    -- (ii) rank P ≤ rank ([P Q]·K)
    kernel-E₁ : ∀ j → ∀ i → dot (R₀ i) (λ l → E₁ l j) ≡ 0#
    kernel-E₁ j i = trans (cat-E₁ Z R i j) refl
    C : Matrix (Solve.nullity R₀) n₁
    C l′ j = dot (Coord R₀ l′) (λ l → E₁ l j)
    E₁≈KC : E₁ ≈ KR ∙ C
    E₁≈KC l j = sym (generators-span R₀ (λ l″ → E₁ l″ j) (kernel-E₁ j) l)
    SE₁≈SKC : S ∙ E₁ ≈ SK ∙ C
    SE₁≈SKC = ≈-trans (∙-congʳ S E₁≈KC) (≈-sym (∙-assoc S KR C))
    rank-P : Solve.rank P ≤ Solve.rank SK
    rank-P = ≤-trans (≤-reflexive (rank-cong (λ i j → sym (cat-E₁ P Q i j))))
               (≤-trans (≤-reflexive (rank-cong SE₁≈SKC)) (Product.rank-productʳ SK C))

  -- The block-triangular matrix [[0 R]; [P Q]].
  triangular : Matrix (m₂ + m₁) (n₁ + n₂)
  triangular = vcat R₀ S

  rank-triangular : Solve.rank P + Solve.rank R ≤ Solve.rank triangular
  rank-triangular = ≤-trans (+-mono-≤ rank-P rank-R)
    (≤-trans (≤-reflexive (+-comm (Solve.rank SK) (Solve.rank R₀))) (≤-reflexive (sym (rank-stack R₀ S))))
