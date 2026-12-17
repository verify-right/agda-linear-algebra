{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ReducedEchelon.Finite {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors)
open import LinearAlgebra.FrobeniusLeg isField inverse nontrivial using (stable⇔leg-zero)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (row)
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse
open import LinearAlgebra.ReducedEchelon.Transport isField nontrivial _≟_ inverse

private
  variable a b n : ℕ

  pack : {M : Matrix a n} {N : Matrix b n} → (∀ i → InSpan N (M i)) → Factors M N
  pack h = (λ i → proj₁ (h i)) , λ i → proj₂ (h i)

  unpack : {M : Matrix a n} {N : Matrix b n} → Factors M N → ∀ i → InSpan N (M i)
  unpack (C , eq) i = C i , eq i

preserves : (M : Matrix a n) → Factors M (basis M) × Factors (basis M) M
preserves M = pack (proj₁ h) , pack (proj₂ h)
  where h = proj₂ (proj₂ (reduce M))

private
  include : (M : Matrix a n) (N : Matrix b n) → form M ≡ form N → Factors M N
  include M N e = pack λ i → compose
    (subst (λ p → InSpan (row (proj₂ p)) (M i)) e (proj₁ (proj₂ (proj₂ (reduce M))) i))
    (proj₂ (proj₂ (proj₂ (reduce N))))

same-space : (M : Matrix a n) (N : Matrix b n) →
  (Factors M N × Factors N M) ⇔ (form M ≡ form N)
same-space M N = mk⇔ (λ (h , g) → canonical M N (unpack h) (unpack g))
  (λ e → include M N e , include N M (sym e))

module _ (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b) where
  private module T = Action σ σ0 σ1 add mul

  leg-fixed : (M : Matrix a n) →
    (Solve.rank (stackM M (T.act M)) ≤ Solve.rank M) ⇔ T.Fixed M
  leg-fixed M = mk⇔
    (λ h → Equivalence.to (T.criterion M) (unpack (Equivalence.to leg h)))
    (λ h → Equivalence.from leg (pack (Equivalence.from (T.criterion M) h)))
    where leg = stable⇔leg-zero σ M

open import Data.Product.Properties using (,-injectiveʳ-UIP)
open import Data.Nat.Properties using (≡-irrelevant; ≤-antisym; ≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (trans; cong)
open import LinearAlgebra.ReducedEchelon isField nontrivial using (RREF; unique; at-pivot)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Kernel; dot)
open import LinearAlgebra.Factorization isField _≟_ inverse using (factor)
open import LinearAlgebra.RankTranspose isField inverse nontrivial
  using (_ᵀ; Id; dot-row; dot-sym; rank-identity; rank-transpose; rank≤columns)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-factor)

-- Natural-number equality has unique proofs by decidable equality.
entrywise : (E F : RREF n a) → Factors (row E) (row F) → Factors (row F) (row E) →
  ∀ i j → row E i j ≡ row F i j
entrywise E F h g i j = cong (λ D → row D i j)
  (,-injectiveʳ-UIP ≡-irrelevant (unique E F (unpack h) (unpack g)))

full-row-rank : (M : Matrix a n) → (∀ v → Kernel (M ᵀ) v → ∀ i → v i ≡ 𝟘) →
  Solve.rank M ≡ a
full-row-rank {a} M trivial = trans (sym (rank-transpose M))
  (≤-antisym (rank≤columns (M ᵀ)) (≤-trans (≤-reflexive (sym (rank-identity a)))
    (rank-factor (M ᵀ) (Id a) (factor (M ᵀ) (Id a) λ v h i →
      trans (dot-row i v) (trivial v h i)))))

height : (M : Matrix a n) → proj₁ (form M) ≡ Solve.rank M
height M = trans (sym (full-row-rank (basis M) trivial))
  (≤-antisym (rank-factor M (basis M) (proj₂ (preserves M)))
    (rank-factor (basis M) M (proj₁ (preserves M))))
  where
  open import LinearAlgebra.ReducedEchelon isField nontrivial using (pivot-column)
  E = proj₂ (form M)
  trivial : ∀ v → Kernel (basis M ᵀ) v → ∀ i → v i ≡ 𝟘
  trivial v h i = trans (sym (at-pivot E v i))
    (trans (dot-sym v ((basis M ᵀ) (pivot-column E i))) (h (pivot-column E i)))
