{-# OPTIONS --safe --without-K #-}
-- The adapted basis in the standard index set (atg_11_2 §2 E).
--
-- `AdaptedBasis.adapted` conjugates a square-zero δ of rank r to the canonical form Xcan over Fin ((r+r)+ν).
-- Reindexing along (r+r)+ν ≡ r+(r+ν) (`Reindex`) identifies Xcan with `SquareZeroExists.X r ν`, the model matrix
-- A·B of the existence proof, so that  δ = g·X·g⁻¹  with g·g⁻¹ = I_n and g⁻¹·g = I_{r+(r+ν)}  (`conjugate-to-model`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.AdaptedBasisReindex {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_; toℕ-injective; toℕ-cast; toℕ-↑ˡ; toℕ-↑ʳ)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot-cong; Field; module Solve)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-congˡ; ∙-congʳ)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-congˡ)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization)
import LinearAlgebra.Reindex isField inverse nontrivial as RI
import LinearAlgebra.AdaptedBasis isField inverse nontrivial as AB
import LinearAlgebra.SquareZeroExists isField inverse nontrivial as SZ

module _ {n} (δ : Matrix n n) (dd : ∀ i j → (δ ∙ δ) i j ≡ 0#) where
  open Factorization δ using (r)
  ν : ℕ.ℕ
  ν = Solve.nullity (AB.Lf′ δ dd)
  N M : ℕ.ℕ
  N = (r ℕ.+ r) ℕ.+ ν
  M = r ℕ.+ (r ℕ.+ ν)

  eq : N ≡ M
  eq = NP.+-assoc r r ν

  g : Fin M → Fin N
  g = Fin.cast (sym eq)
  f : Fin N → Fin M
  f = Fin.cast eq

  fg : ∀ i → f (g i) ≡ i
  fg i = toℕ-injective (trans (toℕ-cast eq (g i)) (toℕ-cast (sym eq) i))
  gf : ∀ j → g (f j) ≡ j
  gf j = toℕ-injective (trans (toℕ-cast (sym eq) (f j)) (toℕ-cast eq j))

  Pm : Matrix M N
  Pm = RI.Pm g f fg gf
  Pt : Matrix N M
  Pt = RI.Pt g f fg gf
  Id-g : ∀ i i′ → Id N (g i) (g i′) ≡ Id M i i′
  Id-g = RI.Id-g g f fg gf

  -- The two embeddings of the unit-row products correspond: g ∘ ι′ = ι and g ∘ κ′ = κ.
  g-ι : ∀ a → g (SZ.ι r ν a) ≡ AB.ι δ dd a
  g-ι a = toℕ-injective (trans (toℕ-cast (sym eq) (SZ.ι r ν a))
    (trans (toℕ-↑ˡ a (r ℕ.+ ν)) (sym (trans (toℕ-↑ˡ (a ↑ˡ r) ν) (toℕ-↑ˡ a r)))))
  g-κ : ∀ b → g (SZ.κ r ν b) ≡ AB.κ δ dd b
  g-κ b = toℕ-injective (trans (toℕ-cast (sym eq) (SZ.κ r ν b))
    (trans (toℕ-↑ʳ r (b ↑ˡ ν)) (trans (cong (r ℕ.+_) (toℕ-↑ˡ b ν)) (sym (trans (toℕ-↑ˡ (r ↑ʳ b) ν) (toℕ-↑ʳ r b))))))

  -- Reindexing Xcan along g gives the model matrix.
  model : ∀ i i′ → (Pm ∙ (AB.Xcan δ dd ∙ Pt)) i i′ ≡ SZ.X r ν i i′
  model i i′ = trans (RI.reindex g f fg gf (AB.Xcan δ dd) i i′)
    (trans (dot-congˡ (λ a → Id N (g i) (AB.ι δ dd a)) (λ a → Id M i (SZ.ι r ν a)) _ (λ a → trans (cong (Id N (g i)) (sym (g-ι a))) (Id-g i (SZ.ι r ν a))))
      (dot-cong (λ a → Id M i (SZ.ι r ν a)) (λ a → trans (cong (λ t → Id N t (g i′)) (sym (g-κ a))) (Id-g (SZ.κ r ν a) i′))))

  conjugate-to-model : ∃ λ (G : Matrix n M) → ∃ λ (Gi : Matrix M n) →
    (δ ≈ G ∙ (SZ.X r ν ∙ Gi)) × (G ∙ Gi ≈ Id n) × (Gi ∙ G ≈ Id M)
  conjugate-to-model = AB.Gg δ dd ∙ Pt , Pm ∙ AB.Gi δ dd ,
    ≈-trans (proj₁ T) (∙-congʳ (AB.Gg δ dd ∙ Pt) (∙-congˡ (Pm ∙ AB.Gi δ dd) model)) , proj₁ (proj₂ T) , proj₂ (proj₂ T)
    where
    T = RI.transport g f fg gf δ (AB.Gg δ dd) (AB.Gi δ dd) (AB.Xcan δ dd) (AB.adapted δ dd) (AB.g-ginv δ dd) (AB.ginv-g δ dd)
