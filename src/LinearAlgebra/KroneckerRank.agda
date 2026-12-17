{-# OPTIONS --safe --without-K #-}
-- rank (A ⊗ B) = rank A · rank B over a finite field 𝔽_q.
-- With the rank factorizations A = F·R, B = F′·R′ and one-sided inverses G·A·S = I, G′·B·S′ = I
-- (`LinearAlgebra.RowBasis`) and the mixed-product law (`Matrix.Kronecker.mixed-product`):
--   upper bound: A ⊗ B = (F ⊗ F′)·(R ⊗ R′) factors through r·r′ columns (`RankSum.rank-through`);
--   lower bound: (G ⊗ G′)·(A ⊗ B)·(S ⊗ S′) = I ⊗ I = I, and rank never increases under products.
-- Reference: R. A. Horn, C. R. Johnson, Topics in Matrix Analysis (1991), Theorem 4.2.15.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KroneckerRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (_*_; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-transpose; ∙-congˡ)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; _ᵀ; rank-transpose; rank-identity)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization)

private
  Id≋I : ∀ k → KR._≋_ (Id k) (KR.I {k})
  Id≋I (N.suc k) Fin.zero Fin.zero = refl
  Id≋I (N.suc k) Fin.zero (Fin.suc j) = refl
  Id≋I (N.suc k) (Fin.suc i) Fin.zero = refl
  Id≋I (N.suc k) (Fin.suc i) (Fin.suc j) = Id≋I k i j

-- rank (X·Y) ≤ rank Y, by transposition.
rank-productˡ : ∀ {a k b} (X : Matrix a k) (Y : Matrix k b) → Solve.rank (X ∙ Y) ≤ Solve.rank Y
rank-productˡ X Y = subst₂′ (Product.rank-productʳ (Y ᵀ) (X ᵀ))
  where
  subst₂′ : Solve.rank ((Y ᵀ) ∙ (X ᵀ)) ≤ Solve.rank (Y ᵀ) → Solve.rank (X ∙ Y) ≤ Solve.rank Y
  subst₂′ h = subst (_≤ Solve.rank Y) (trans (sym (rank-cong (∙-transpose X Y))) (rank-transpose (X ∙ Y)))
    (subst (Solve.rank ((Y ᵀ) ∙ (X ᵀ)) ≤_) (rank-transpose Y) h)

module _ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) where
  private
    module FA = Factorization A
    module FB = Factorization B

  kronecker-rank : Solve.rank (A KR.⊗ B) ≡ Solve.rank A * Solve.rank B
  kronecker-rank = ≤-antisym upper lower
    where
    split : (A KR.⊗ B) ≈ ((FA.F KR.⊗ FB.F) ∙ (FA.R KR.⊗ FB.R))
    split = ≈-trans (KR.⊗-cong FA.factor FB.factor) (≈-sym (KR.mixed-product FA.F FB.F FA.R FB.R))
    upper : Solve.rank (A KR.⊗ B) ≤ Solve.rank A * Solve.rank B
    upper = subst (Solve.rank (A KR.⊗ B) ≤_) (cong₂ _*_ FA.rank-r FB.rank-r)
      (≤-trans (≤-reflexive (rank-cong split)) (rank-through (FA.F KR.⊗ FB.F) (FA.R KR.⊗ FB.R)))
    sandwich : (((FA.G KR.⊗ FB.G) ∙ (A KR.⊗ B)) ∙ (FA.S KR.⊗ FB.S)) ≈ Id (FA.r * FB.r)
    sandwich = ≈-trans (∙-congˡ (FA.S KR.⊗ FB.S) (KR.mixed-product FA.G FB.G A B))
      (≈-trans (KR.mixed-product (FA.G ∙ A) (FB.G ∙ B) FA.S FB.S)
      (≈-trans (KR.⊗-cong FA.sandwich FB.sandwich)
      (λ i j → trans (KR.⊗-cong (Id≋I FA.r) (Id≋I FB.r) i j) (trans (KR.identity {FA.r} {FB.r} i j) (sym (Id≋I (FA.r * FB.r) i j))))))
    lower : Solve.rank A * Solve.rank B ≤ Solve.rank (A KR.⊗ B)
    lower = subst (_≤ Solve.rank (A KR.⊗ B)) (trans (rank-identity _) (cong₂ _*_ FA.rank-r FB.rank-r))
      (≤-trans (≤-reflexive (sym (rank-cong sandwich)))
      (≤-trans (Product.rank-productʳ ((FA.G KR.⊗ FB.G) ∙ (A KR.⊗ B)) (FA.S KR.⊗ FB.S)) (rank-productˡ (FA.G KR.⊗ FB.G) (A KR.⊗ B))))
