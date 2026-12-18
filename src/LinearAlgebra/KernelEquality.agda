{-# OPTIONS --safe --without-K #-}
-- Over a finite field, nested kernels of equal dimension are equal (`kernel-⊇`):
--   ker A ⊆ ker B and nullity A = nullity B  imply  ker B ⊆ ker A.
-- With K the kernel generators and Coord the coordinates (`KernelBasis`): K A = K B · C for C = Coord B · K A, and
-- E = Coord A · K B is a left inverse of C. Both are square, so C · E = I (`SquareInverse.left⇒right`), whence
-- K B = K A · E.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelEquality {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open import LinearAlgebra.KernelFactor isField inverse nontrivial using (kernel-factor)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-sym; ≈-trans; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-right; zero-left)
open import LinearAlgebra.SquareInverse Field using (left⇒right)
open import Matrix.Base (CommutativeRing.semiring Field) using (I)

private
  I≡Id : ∀ {n} (i j : Fin n) → I i j ≡ Id n i j
  I≡Id zero zero = refl
  I≡Id zero (suc j) = refl
  I≡Id (suc i) zero = refl
  I≡Id (suc i) (suc j) = I≡Id i j

  -- Square C with left inverse E has E as right inverse.
  right-inv : ∀ {ν μ} → ν ≡ μ → (C : Matrix μ ν) (E : Matrix ν μ) → (E ∙ C) ≈ Id ν → (C ∙ E) ≈ Id μ
  right-inv refl C E h i j = trans (left⇒right C E (λ a b → trans (h a b) (sym (I≡Id a b))) i j) (I≡Id i j)

module _ {a b n} (A : Matrix a n) (B : Matrix b n) (inc : ∀ x → Kernel A x → Kernel B x)
         (eq : Solve.nullity A ≡ Solve.nullity B) where

  private
    C = Coord B ∙ K A
    E = Coord A ∙ K B

    factor : K A ≈ (K B ∙ C)
    factor = kernel-factor B (K A) (λ i l → inc (λ j → K A j l) (λ i′ → kernel-generators A i′ l) i)

    EC : (E ∙ C) ≈ Id (Solve.nullity A)
    EC = ≈-trans (∙-assoc (Coord A) (K B) C) (≈-trans (∙-congʳ (Coord A) (≈-sym factor)) (coordinates-of-generators A))

    KB : K B ≈ (K A ∙ E)
    KB = ≈-sym (≈-trans (∙-congˡ E factor)
      (≈-trans (∙-assoc (K B) C E) (≈-trans (∙-congʳ (K B) (right-inv eq C E EC)) (Id-right (K B)))))


  kernel-⊇ : ∀ x → Kernel B x → Kernel A x
  kernel-⊇ x kB i = trans (∙-congʳ A factorX i zero) (trans (≈-sym (∙-assoc A (K B) Y) i zero) (zero-left Y AKB i zero))
    where
    X : Matrix n 1
    X j _ = x j
    Y = Coord B ∙ X
    factorX : X ≈ (K B ∙ Y)
    factorX = kernel-factor B X (λ l _ → kB l)
    AKB : ∀ i′ l → (A ∙ K B) i′ l ≡ 𝟘
    AKB i′ l = trans (∙-congʳ A KB i′ l) (trans (≈-sym (∙-assoc A (K A) E) i′ l) (zero-left E (kernel-generators A) i′ l))
