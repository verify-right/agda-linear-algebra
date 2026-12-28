{-# OPTIONS --safe --without-K #-}
-- Nullity of a stacked system: nullity [R; S] = nullity (S·K_R).
--
-- Let K_R (n × ν) be the kernel generators of R (`LinearAlgebra.KernelBasis`). A vector x
-- with R x = 0 is K_R y with y = Coord_R x, and S x = (S K_R) y. So the kernel of the vcat
-- [R; S] is parametrized by the kernel of S·K_R: if K′, D′ are the generators and coordinates of
-- S·K_R, then E = K_R·K′ and D = D′·Coord_R satisfy the hypotheses of
-- `LinearAlgebra.KernelDimension.kernel-nullity` for H = [R; S].
-- Consequence (rank–nullity): rank [R; S] = rank R + rank (S·K_R), i.e. the number of independent
-- conditions S imposes on the solution space of R. This is the dimension count behind
-- positive primitive (pp) formulas: dim S(ker R) = rank [R; S] − rank R, where S(ker R) is the image
-- of the kernel of R under the coordinates S.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.KernelRestriction {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_+_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; module ≡-Reasoning)
open import Data.Nat.Properties using (+-cancelʳ-≡; +-assoc)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot; dot-cong; module Solve; Kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelBasis isField inverse nontrivial
  using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congʳ; ∙-congˡ; Id-left)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack-zero; stack-top; stack-bottom)
open import Matrix.Concat using (vcat)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open CommutativeRing Field using (0#; zeroˡ)

private
  dot-zero : ∀ {n} (r : Fin n → Fin q) (x : Fin n → Fin q) → (∀ j → r j ≡ 0#) → dot r x ≡ 0#
  dot-zero {n} r x z = trans (sum-cong-≋ {n} (λ j → trans (cong (λ t → t ⊗′ x j) (z j)) (zeroˡ _))) (zeros n)
    where _⊗′_ = CommutativeRing._*_ Field

  -- (A·B)·C = 0 when A·B = 0.
  zero-∙ : ∀ {a b c d} (A : Matrix a b) (B : Matrix b c) (C : Matrix c d) →
    (∀ i k → (A ∙ B) i k ≡ 0#) → ∀ i k → (A ∙ (B ∙ C)) i k ≡ 0#
  zero-∙ A B C z i k = trans (sym (∙-assoc A B C i k)) (dot-zero (λ j → (A ∙ B) i j) _ (z i))

module _ {m s n : ℕ} (R : Matrix m n) (S : Matrix s n) where
  private
    KR = K R
    SK : Matrix s (Solve.nullity R)
    SK = S ∙ KR
    K′ = K SK
    D′ = Coord SK
    E : Matrix n (Solve.nullity SK)
    E = KR ∙ K′
    D : Matrix (Solve.nullity SK) n
    D = D′ ∙ Coord R

  stack-nullity : Solve.nullity (vcat R S) ≡ Solve.nullity SK
  stack-nullity = kernel-nullity (vcat R S) E D HE DE span
    where
    HE : ∀ i k → (vcat R S ∙ E) i k ≡ 0#
    HE = stack-zero R S E (zero-∙ R KR K′ (kernel-generators R))
           (λ i k → trans (sym (∙-assoc S KR K′ i k)) (kernel-generators SK i k))
    DE : ∀ i k → (D ∙ E) i k ≡ Id _ i k
    DE = ≈-trans (∙-assoc D′ (Coord R) E)
         (≈-trans (∙-congʳ D′ (≈-trans (≈-sym (∙-assoc (Coord R) KR K′))
                    (≈-trans (∙-congˡ K′ (coordinates-of-generators R)) (Id-left K′))))
                  (coordinates-of-generators SK))

    span : ∀ x → Kernel (vcat R S) x → ∀ j → dot (E j) (λ i → dot (D i) x) ≡ x j
    span x ker j = trans (Product.assoc KR K′ j _) (trans (dot-cong (KR j) inner) (ex j))
      where
      y : Fin _ → Fin q
      y l = dot (Coord R l) x
      ex : ∀ j → dot (KR j) y ≡ x j
      ex = generators-span R x (stack-top R S x ker)
      ky : Kernel SK y
      ky i = trans (Product.assoc S KR i y) (trans (dot-cong (S i) ex) (stack-bottom R S x ker i))
      v-eq : ∀ i → dot (D i) x ≡ dot (D′ i) y
      v-eq i = Product.assoc D′ (Coord R) i x
      inner : ∀ l → dot (K′ l) (λ i → dot (D i) x) ≡ y l
      inner l = trans (dot-cong (K′ l) v-eq) (generators-span SK y ky l)

  -- rank [R; S] = rank R + rank (S·K_R).
  rank-stack : Solve.rank (vcat R S) ≡ Solve.rank R ℕ.+ Solve.rank SK
  rank-stack = +-cancelʳ-≡ (Solve.nullity SK) _ _ eq
    where
    open ≡-Reasoning
    eq : Solve.rank (vcat R S) ℕ.+ Solve.nullity SK ≡ (Solve.rank R ℕ.+ Solve.rank SK) ℕ.+ Solve.nullity SK
    eq = begin
      Solve.rank (vcat R S) ℕ.+ Solve.nullity SK ≡⟨ cong (Solve.rank (vcat R S) ℕ.+_) (sym stack-nullity) ⟩
      Solve.rank (vcat R S) ℕ.+ Solve.nullity (vcat R S) ≡⟨ Solve.rank-nullity (vcat R S) ⟩
      n ≡⟨ sym (Solve.rank-nullity R) ⟩
      Solve.rank R ℕ.+ Solve.nullity R ≡⟨ cong (Solve.rank R ℕ.+_) (sym (Solve.rank-nullity SK)) ⟩
      Solve.rank R ℕ.+ (Solve.rank SK ℕ.+ Solve.nullity SK) ≡⟨ sym (+-assoc (Solve.rank R) (Solve.rank SK) (Solve.nullity SK)) ⟩
      (Solve.rank R ℕ.+ Solve.rank SK) ℕ.+ Solve.nullity SK ∎

  -- Directed gap of kernels: dim ker R − dim (ker R ∩ ker S) = rank (S·K_R).
  -- (ker R ∩ ker S = ker [R; S], so this is `rel (ker R) (ker S)` for the dimension valuation.)
  gap-rank : Solve.rank SK ℕ.+ Solve.nullity (vcat R S) ≡ Solve.nullity R
  gap-rank = trans (cong (Solve.rank SK ℕ.+_) stack-nullity) (Solve.rank-nullity SK)
