{-# OPTIONS --safe --without-K #-}
-- Rank factorization over a finite field 𝔽_q.
--   * `kernel-trivial`: nullity M = 0 implies ker M = 0.
--   * `left-inverse`: nullity M = 0 gives G with G·M = I (each unit row lies in the row space of M).
--   * For A : m × n, `Factorization A` gives R : r × n (rows: generators of ker (K_Aᵀ), a basis of the
--     row space), S : n × r with R·S = I, F = A·S, and A = F·R, where r = nullity (K_Aᵀ) = rank A.
--     F has nullity 0, so it has a left inverse G, and G·A·S = I_r.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RowBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive; +-cancelˡ-≡; +-comm; +-identityʳ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open CommutativeRing Field using (0#; zeroʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
open import LinearAlgebra.Factorization isField _≟_ inverse using (row-factor)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-sym)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; dot-sym; rank≤columns; rank-transpose)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; coordinates-of-generators; generators-span; generator-rank)

private
  dot-empty : ∀ {k} → k ≡ 0 → (u v : Row k) → dot u v ≡ 0#
  dot-empty refl u v = refl

kernel-trivial : ∀ {m n} (M : Matrix m n) → Solve.nullity M ≡ 0 → ∀ x → Kernel M x → ∀ j → x j ≡ 0#
kernel-trivial M ν0 x kx j = trans (sym (generators-span M x kx j)) (dot-empty ν0 _ _)

left-inverse : ∀ {m n} (M : Matrix m n) → Solve.nullity M ≡ 0 → Σ (Matrix n m) λ G → (G ∙ M) ≈ Id n
left-inverse {m} {n} M ν0 = G , eq
  where
  unit : Fin n → Row n
  unit i j = Id n i j
  span : ∀ i → _
  span i = row-factor M (unit i) λ v kv → trans (dot-cong (unit i) (λ j → kernel-trivial M ν0 v kv j)) (zeros (unit i))
    where
    zeros : ∀ (u : Row n) → dot u (λ _ → 0#) ≡ 0#
    zeros u = trans (sum-cong-≋ (λ j → zeroʳ (u j))) (sum-zero n)
      where open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using () renaming (sum-replicate-zero to sum-zero)
  G : Matrix n m
  G i = proj₁ (span i)
  -- (G ∙ M) i j = dot (G i) (column j of M) = unit i j.
  eq : (G ∙ M) ≈ Id n
  eq i j = sym (proj₂ (span i) j)

module Factorization {m n} (A : Matrix m n) where
  private
    Kᴬ = K A
    Kᵀ : Matrix (Solve.nullity A) n
    Kᵀ = Kᴬ ᵀ
    K′ = K Kᵀ
    C′ = Coord Kᵀ

  r : ℕ
  r = Solve.nullity Kᵀ

  R : Matrix r n
  R c j = K′ j c

  S : Matrix n r
  S j c = C′ c j

  right-inverse : (R ∙ S) ≈ Id r
  right-inverse c c′ = trans (dot-sym (R c) (λ j → S j c′)) (trans (coordinates-of-generators Kᵀ c′ c) (Id-sym r c c′))

  F : Matrix m r
  F = A ∙ S

  -- Rows of A annihilate ker A, so they lie in ker (K_Aᵀ).
  private
    row-kernel : ∀ i → Kernel Kᵀ (A i)
    row-kernel i c = trans (dot-sym (Kᵀ c) (A i)) (kernel-generators A i c)

  factor : A ≈ (F ∙ R)
  factor i j = trans (sym (generators-span Kᵀ (A i) (row-kernel i) j))
    (trans (dot-cong (K′ j) (λ c → dot-sym (C′ c) (A i))) (dot-sym (K′ j) _))

  rank-r : r ≡ Solve.rank A
  rank-r = +-cancelˡ-≡ (Solve.nullity A) r (Solve.rank A)
    (trans (cong (_+ r) (sym (trans (rank-transpose Kᴬ) (generator-rank A))))
    (trans (Solve.rank-nullity Kᵀ) (trans (sym (Solve.rank-nullity A)) (+-comm (Solve.rank A) (Solve.nullity A)))))

  rank-F : Solve.rank F ≡ r
  rank-F = ≤-antisym (rank≤columns F)
    (subst (_≤ Solve.rank F) (sym rank-r)
      (≤-trans (≤-reflexive (rank-cong′ factor)) (Product.rank-productʳ F R)))
    where
    open import LinearAlgebra.RankPreimage isField inverse nontrivial using () renaming (rank-cong to rank-cong′)

  nullity-F : Solve.nullity F ≡ 0
  nullity-F = +-cancelˡ-≡ (Solve.rank F) _ _ (trans (Solve.rank-nullity F) (trans (sym rank-F) (sym (+-identityʳ _))))

  G : Matrix r m
  G = proj₁ (left-inverse F nullity-F)

  sandwich : ((G ∙ A) ∙ S) ≈ Id r
  sandwich = ≈-trans (∙-assoc G A S) (proj₂ (left-inverse F nullity-F))
