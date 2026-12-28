{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ThreeSubspaceDefect {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor; factor-kernel)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel; rank-equality⇔factors)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.Grassmann isField inverse nontrivial using (grassmann; preimage-quotient-dimension)
open import LinearAlgebra.BivariantRank isField inverse nontrivial using (relativeRank; rank-equation)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.Presentation (CommutativeRing.semiring Field) using (Obj)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)
open import Freyd.SecondIsomorphism Field using (module Quotients)

private
  rank : ∀ {m n} → Matrix m n → ℕ
  rank = Solve.rank

  swap-tail : ∀ a b c → (a + b) + c ≡ (a + c) + b
  swap-tail a b c = trans (+-assoc a b c)
    (trans (cong (a +_) (+-comm b c)) (sym (+-assoc a c b)))

  intersect-lower : ∀ {g a b n} (G : Matrix g n) (A : Matrix a n) (B : Matrix b n) →
    Factors G A → Factors G B → Factors G (Pullback.intersection fieldWeakKernel A B)
  intersect-lower G A B (u , e) (v , f) =
    let result = Pullback.intersection-factors fieldWeakKernel A B u v
                   (λ i j → trans (sym (e i j)) (f i j))
    in proj₁ result , λ i j → trans (e i j) (sym (proj₂ result i j))

module _ {a b c n} (A : Matrix a n) (B : Matrix b n) (C : Matrix c n) where
  private
    BC-sum = vcat B C
    total = vcat A BC-sum
    module AB = Pullback fieldWeakKernel A B
    module AC = Pullback fieldWeakKernel A C
    module BC = Pullback fieldWeakKernel B C
    module Top = Pullback fieldWeakKernel A BC-sum
    module Triple = Pullback fieldWeakKernel AB.intersection AC.intersection

  numerator = Top.intersection
  denominator = vcat AB.intersection AC.intersection
  tripleIntersection = Triple.intersection

  private
    module Defect = Quotients fieldWeakKernel numerator denominator

  defectPresentation = Defect.left

  defectDimension : ℕ
  defectDimension = relativeRank numerator denominator

  defect-presentation-dimension :
    Solve.nullity (Obj.ρ defectPresentation)
      ≡ defectDimension
  defect-presentation-dimension = preimage-quotient-dimension numerator denominator

  denominator-in-numerator : Factors denominator numerator
  denominator-in-numerator = factor numerator denominator λ x k →
    Equivalence.from (stack-kernel AB.intersection AC.intersection x)
      (factor-kernel numerator AB.intersection AB-in-top x k ,
       factor-kernel numerator AC.intersection AC-in-top x k)
    where
    AB-in-BC : Factors AB.intersection BC-sum
    AB-in-BC = factor BC-sum AB.intersection λ x k →
      factor-kernel B AB.intersection (AB.rightCoefficients , AB.agrees) x
        (proj₁ (Equivalence.to (stack-kernel B C x) k))
    AC-in-BC : Factors AC.intersection BC-sum
    AC-in-BC = factor BC-sum AC.intersection λ x k →
      factor-kernel C AC.intersection (AC.rightCoefficients , AC.agrees) x
        (proj₂ (Equivalence.to (stack-kernel B C x) k))
    AB-in-top : Factors AB.intersection numerator
    AB-in-top = intersect-lower AB.intersection A BC-sum (AB.preimage , λ _ _ → refl) AB-in-BC
    AC-in-top : Factors AC.intersection numerator
    AC-in-top = intersect-lower AC.intersection A BC-sum (AC.preimage , λ _ _ → refl) AC-in-BC

  private
    numerator-split : rank numerator ≡ defectDimension + rank denominator
    numerator-split =
      trans (sym (Equivalence.from (rank-equality⇔factors numerator denominator) denominator-in-numerator))
        (trans (rank-equation numerator denominator) (+-comm (rank denominator) defectDimension))

  corrected-inclusion-exclusion :
    ((rank total + defectDimension) + (rank AB.intersection + rank AC.intersection)) + rank BC.intersection
      ≡ ((rank A + rank B) + rank C) + rank tripleIntersection
  corrected-inclusion-exclusion = trans
    (cong (λ k → ((rank total + defectDimension) + k) + rank BC.intersection)
      (sym (grassmann AB.intersection AC.intersection)))
    (trans (cong (_+ rank BC.intersection)
      (sym (+-assoc (rank total + defectDimension) (rank denominator) (rank tripleIntersection))))
      (trans (swap-tail ((rank total + defectDimension) + rank denominator) (rank tripleIntersection) (rank BC.intersection))
        (cong (_+ rank tripleIntersection) sum-with-defect)))
    where
    sum-with-defect : ((rank total + defectDimension) + rank denominator) + rank BC.intersection
      ≡ (rank A + rank B) + rank C
    sum-with-defect = trans (cong (_+ rank BC.intersection)
      (trans (+-assoc (rank total) defectDimension (rank denominator))
        (trans (cong (rank total +_) (sym numerator-split)) (grassmann A BC-sum))))
      (trans (+-assoc (rank A) (rank BC-sum) (rank BC.intersection))
        (trans (cong (rank A +_) (grassmann B C)) (sym (+-assoc (rank A) (rank B) (rank C)))))
