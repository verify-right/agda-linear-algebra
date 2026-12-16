{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ConditionalInformation {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; _+_)
open import Data.Nat.Properties using (+-assoc; +-cancelˡ-≡; +-identityʳ)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor; factor-kernel)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; stack-kernel; rank-equality⇔factors)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rel-kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.Grassmann isField inverse nontrivial using (grassmann)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)

private
  rank : ∀ {m n} → Matrix m n → ℕ
  rank = Solve.rank

  rank-from-kernel : ∀ {m p n} (L : Matrix m n) (M : Matrix p n) →
    (∀ x → Kernel L x ⇔ Kernel M x) → rank L ≡ rank M
  rank-from-kernel L M same = Data.Nat.Properties.+-cancelʳ-≡ (Solve.nullity L) _ _
    (trans (Solve.rank-nullity L)
      (trans (sym (Solve.rank-nullity M))
        (cong (rank M +_) (sym (same-kernel L M (λ x → Equivalence.to (same x))
                                              (λ x → Equivalence.from (same x)))))))

module _ {a b c n} (A : Matrix a n) (B : Matrix b n) (C : Matrix c n) where
  private
    AC = stackM A C
    BC = stackM B C
    ABC = stackM A BC
    module Meet = Pullback fieldWeakKernel AC BC

  conditionedIntersection = Meet.intersection

  -- Relative dimension of the intersection over the conditioning space.
  information : ℕ
  information = rank (conditionedIntersection ∙ K C)

  contains-condition : Factors C conditionedIntersection
  contains-condition = (λ i j → W i j) , λ i j → sym (matches i j)
    where
    in-AC = factor AC C (λ x k → proj₂ (Equivalence.to (stack-kernel A C x) k))
    in-BC = factor BC C (λ x k → proj₂ (Equivalence.to (stack-kernel B C x) k))
    lift = Meet.intersection-factors (proj₁ in-AC) (proj₁ in-BC)
      (λ i j → trans (sym (proj₂ in-AC i j)) (proj₂ in-BC i j))
    W = proj₁ lift
    matches = λ i j → trans (proj₂ lift i j) (sym (proj₂ in-AC i j))

  private
    stack-with-condition : rank (stackM conditionedIntersection C) ≡ rank conditionedIntersection
    stack-with-condition =
      Equivalence.from (rank-equality⇔factors conditionedIntersection C) contains-condition

    join-rank : rank (stackM AC BC) ≡ rank ABC
    join-rank = rank-from-kernel (stackM AC BC) ABC λ x →
      mk⇔ (λ k → let pair = Equivalence.to (stack-kernel AC BC x) k
                  in Equivalence.from (stack-kernel A BC x)
                    (proj₁ (Equivalence.to (stack-kernel A C x) (proj₁ pair)) , proj₂ pair))
          (λ k → let pair = Equivalence.to (stack-kernel A BC x) k
                  in Equivalence.from (stack-kernel AC BC x)
                    (Equivalence.from (stack-kernel A C x)
                      (proj₁ pair , proj₂ (Equivalence.to (stack-kernel B C x) (proj₂ pair))) , proj₂ pair))

  intersection-dimension : rank C + information ≡ rank conditionedIntersection
  intersection-dimension = trans (sym (rel-kernel conditionedIntersection C)) stack-with-condition

  -- The conditional information identity in field-symbol units.
  conditional-rank : (rank ABC + rank C) + information ≡ rank AC + rank BC
  conditional-rank = trans (+-assoc (rank ABC) (rank C) information)
    (trans (cong (rank ABC +_) intersection-dimension)
      (trans (cong (_+ rank conditionedIntersection) (sym join-rank)) (grassmann AC BC)))

  zero-information⇔contained : (information ≡ zero) ⇔ Factors conditionedIntersection C
  zero-information⇔contained = mk⇔ to from
    where
    to : information ≡ zero → Factors conditionedIntersection C
    to e = Equivalence.to (rank-equality⇔factors C conditionedIntersection)
      (trans (rank-from-kernel (stackM C conditionedIntersection) (stackM conditionedIntersection C)
        (λ x → mk⇔ (λ k → let p = Equivalence.to (stack-kernel C conditionedIntersection x) k
                          in Equivalence.from (stack-kernel conditionedIntersection C x) (proj₂ p , proj₁ p))
                    (λ k → let p = Equivalence.to (stack-kernel conditionedIntersection C x) k
                          in Equivalence.from (stack-kernel C conditionedIntersection x) (proj₂ p , proj₁ p))))
        (trans (rel-kernel conditionedIntersection C) (trans (cong (rank C +_) e) (+-identityʳ (rank C)))))

    from : Factors conditionedIntersection C → information ≡ zero
    from f = +-cancelˡ-≡ (rank C) information zero
      (trans intersection-dimension
        (trans (rank-from-kernel conditionedIntersection C (λ x → mk⇔
          (factor-kernel conditionedIntersection C contains-condition x)
          (factor-kernel C conditionedIntersection f x))) (sym (+-identityʳ (rank C)))))

  zero-information⇔rank-additive :
    (information ≡ zero) ⇔ (rank AC + rank BC ≡ rank ABC + rank C)
  zero-information⇔rank-additive = mk⇔
    (λ e → trans (sym conditional-rank) (trans (cong ((rank ABC + rank C) +_) e) (+-identityʳ _)))
    (λ e → +-cancelˡ-≡ (rank ABC + rank C) information zero
      (trans conditional-rank (trans e (sym (+-identityʳ _)))))
