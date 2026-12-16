{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.Grassmann {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-cancelˡ-≡; ≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse
  using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open CommutativeRing Field using (0#; zeroʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; rank-transpose; rank-identity; rank≤columns; dot-sym)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span; coordinates-of-generators)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.Factorization isField _≟_ inverse using (comb; row-factor; kernel-mono)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-factor; rank-product)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; rank-equality⇔factors)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rel-kernel; rank-cong)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)

module _ {a b n} (A : Matrix a n) (B : Matrix b n) where
  private
    module P = Pullback fieldWeakKernel A B
    -- The kernel of H consists of coefficients u for which uA belongs to the span of B.
    H = (A ∙ K B) ᵀ
    D = ((A ᵀ) ∙ K H) ᵀ

    evaluate : ∀ (u : Row a) j → dot (H j) u ≡ dot (comb u A) (λ l → K B l j)
    evaluate u j = trans (dot-sym (H j) u) (dot-dot u A (λ l → K B l j))

    in-B : ∀ (u : Row a) → Kernel H u → ∃ λ (v : Row b) → ∀ j → comb u A j ≡ comb v B j
    in-B u ker = row-factor B (comb u A) vanishes
      where
      vanishes : ∀ x → Kernel B x → dot (comb u A) x ≡ 0#
      vanishes x kx =
        trans (sym (dot-cong (comb u A) (generators-span B x kx)))
          (trans (dot-dot (comb u A) (K B) coefficients)
            (trans (dot-sym (comb (comb u A) (K B)) coefficients)
              (trans (dot-cong coefficients (λ i → trans (sym (evaluate u i)) (ker i)))
                (trans (sum-cong-≋ {Solve.nullity B} (λ i → zeroʳ (coefficients i))) (zeros (Solve.nullity B))))))
        where
        coefficients = λ i → dot (Coord B i) x

    preimage-kernel : ∀ i → Kernel H (P.preimage i)
    preimage-kernel i j = trans (evaluate (P.preimage i) j)
      (kernel-mono B (P.rightCoefficients i) (comb (P.preimage i) A) (P.agrees i)
        (λ l → K B l j) (λ k → kernel-generators B k j))

    coeff : ∀ i → ∃ λ (v : Row b) → ∀ j → comb (λ l → K H l i) A j ≡ comb v B j
    coeff i = in-B (λ l → K H l i) (λ j → kernel-generators H j i)

    factor-preimage : ∀ i → ∃ λ (L : Matrix 1 P.generators) →
      ∀ k j → (L ∙ P.preimage) k j ≡ K H j i
    factor-preimage i = let
      f = P.factor (λ _ l → K H l i) (λ _ → proj₁ (coeff i)) (λ _ → proj₂ (coeff i))
      in proj₁ f , proj₁ (proj₂ f)

    rank-preimage : Solve.rank P.preimage ≡ Solve.nullity H
    rank-preimage = trans (≤-antisym
      (rank-factor (K H ᵀ) P.preimage
        ((λ i k → dot (Coord H k) (P.preimage i)) ,
          λ i j → trans (sym (generators-span H (P.preimage i) (preimage-kernel i) j))
            (dot-sym (K H j) (λ k → dot (Coord H k) (P.preimage i)))))
      (rank-factor P.preimage (K H ᵀ) ((λ i → proj₁ (factor-preimage i) Fin.zero) ,
        λ i j → sym (proj₂ (factor-preimage i) Fin.zero j))))
      (trans (rank-transpose (K H))
        (≤-antisym (rank≤columns (K H))
          (≤-trans (≤-reflexive (trans (sym (rank-identity (Solve.nullity H)))
            (sym (rank-cong {X = Coord H ∙ K H} {Y = Id (Solve.nullity H)}
              (coordinates-of-generators H)))))
            (rank-product (Coord H) (K H)))))

    rank-intersection : Solve.rank D ≡ Solve.rank P.intersection
    rank-intersection = ≤-antisym
      (rank-factor P.intersection D ((λ i → proj₁ (factor-D i) Fin.zero) ,
        λ i j → trans (dot-sym ((A ᵀ) j) (λ l → K H l i)) (sym (proj₂ (factor-D i) Fin.zero j))))
      (rank-factor D P.intersection ((λ i k → dot (Coord H k) (P.preimage i)) ,
        λ i j → trans (dot-sym (P.preimage i) ((A ᵀ) j))
          (trans (sym (dot-cong ((A ᵀ) j) (generators-span H (P.preimage i) (preimage-kernel i))))
          (trans (dot-dot ((A ᵀ) j) (K H) (λ k → dot (Coord H k) (P.preimage i)))
            (dot-sym (λ k → D k j) (λ k → dot (Coord H k) (P.preimage i)))))))
      where
      factor-D : ∀ i → ∃ λ (L : Matrix 1 P.generators) →
        ∀ k j → (L ∙ P.intersection) k j ≡ comb (λ l → K H l i) A j
      factor-D i = P.intersection-factors (λ _ l → K H l i) (λ _ → proj₁ (coeff i))
        (λ _ → proj₂ (coeff i))

    -- Apply relative rank to the coefficient map Aᵀ and its composite H.
    -- This counts the image of the restricted map even when A has redundant rows.
    rank-A : Solve.rank A ≡ Solve.rank (A ∙ K B) + Solve.rank P.intersection
    rank-A = trans (sym (rank-transpose A))
      (trans (sym (Equivalence.from (rank-equality⇔factors (A ᵀ) H)
        (K B ᵀ , λ j l → dot-sym (A l) (λ k → K B k j))))
        (trans (rel-kernel (A ᵀ) H)
          (cong₂ _+_ (rank-transpose (A ∙ K B))
            (trans (sym (rank-transpose ((A ᵀ) ∙ K H))) rank-intersection))))

  preimage-quotient-dimension : Solve.nullity P.preimage ≡ Solve.rank (A ∙ K B)
  preimage-quotient-dimension = +-cancelˡ-≡ (Solve.nullity H) _ _
    (trans (cong (_+ Solve.nullity P.preimage) (sym rank-preimage))
      (trans (Solve.rank-nullity P.preimage)
        (trans (sym (Solve.rank-nullity H))
          (trans (+-comm (Solve.rank H) (Solve.nullity H))
            (cong (Solve.nullity H +_) (rank-transpose (A ∙ K B)))))))

  grassmann : Solve.rank (stackM A B) + Solve.rank P.intersection ≡ Solve.rank A + Solve.rank B
  grassmann = trans (cong (_+ Solve.rank P.intersection) (rel-kernel A B))
    (trans (+-assoc (Solve.rank B) (Solve.rank (A ∙ K B)) (Solve.rank P.intersection))
      (trans (cong (Solve.rank B +_) (sym rank-A)) (+-comm (Solve.rank B) (Solve.rank A))))
