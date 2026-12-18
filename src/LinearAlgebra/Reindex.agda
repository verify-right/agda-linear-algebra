{-# OPTIONS --safe --without-K #-}
-- Reindexing a matrix along a bijection of index sets (atg_11_2 §2 E).
--
-- For mutually inverse g : Fin M → Fin N and f : Fin N → Fin M, the matrices
--   Pm i j = [g i = j]  (M × N)      Pt j i = [j = g i]  (N × M)
-- satisfy Pt·Pm = I_N and Pm·Pt = I_M, and conjugation by them is reindexing:
--   (Pm · (C · Pt)) i i′ = C (g i) (g i′)                                    (`reindex`).
-- Hence a factorization δ = G·C·G⁻¹ over Fin N transports to δ = (G·Pt)·(Pm·C·Pt)·(Pm·G⁻¹) over Fin M (`transport`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.Reindex {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; dot-cong)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import Counting.Finite using (does-⇔)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-congˡ)

module _ {M N : ℕ} (g : Fin M → Fin N) (f : Fin N → Fin M)
  (fg : ∀ i → f (g i) ≡ i) (gf : ∀ j → g (f j) ≡ j) where

  Pm : Matrix M N
  Pm i j = Id N (g i) j

  Pt : Matrix N M
  Pt j i = Id N j (g i)

  Id-g : ∀ i i′ → Id N (g i) (g i′) ≡ Id M i i′
  Id-g i i′ = cong (λ t → if t then _ else _) (does-⇔ (λ e → trans (sym (fg i)) (trans (cong f e) (fg i′))) (cong g) (g i ≟ g i′) (i ≟ i′))
    where open CommutativeRing Field using (0#; 1#)

  PmPt : Pm ∙ Pt ≈ Id M
  PmPt i i′ = trans (dot-row (g i) (λ j → Pt j i′)) (Id-g i i′)

  Pt≡ : ∀ j i → Pt j i ≡ Id M (f j) i
  Pt≡ j i = trans (cong (λ t → Id N t (g i)) (sym (gf j))) (Id-g (f j) i)

  PtPm : Pt ∙ Pm ≈ Id N
  PtPm j j′ = trans (dot-congˡ (Pt j) (Id M (f j)) (λ i → Pm i j′) (Pt≡ j))
    (trans (dot-row (f j) (λ i → Pm i j′)) (cong (λ t → Id N t j′) (gf j)))

  reindex : (C : Matrix N N) → ∀ i i′ → (Pm ∙ (C ∙ Pt)) i i′ ≡ C (g i) (g i′)
  reindex C i i′ = trans (dot-row (g i) (λ k → (C ∙ Pt) k i′)) (dot-col (C (g i)) (g i′))

  -- Pt · (Pm · Y) = Y.
  K : ∀ {k} (Y : Matrix N k) → Pt ∙ (Pm ∙ Y) ≈ Y
  K Y = ≈-trans (≈-sym (∙-assoc Pt Pm Y)) (≈-trans (∙-congˡ Y PtPm) (Id-left Y))

  -- Transport of a factorization δ = G·(C·G⁻¹) along the bijection.
  transport : ∀ {n} (δ : Matrix n n) (G : Matrix n N) (Gi : Matrix N n) (C : Matrix N N) →
    δ ≈ G ∙ (C ∙ Gi) → G ∙ Gi ≈ Id n → Gi ∙ G ≈ Id N →
    (δ ≈ (G ∙ Pt) ∙ ((Pm ∙ (C ∙ Pt)) ∙ (Pm ∙ Gi))) × ((G ∙ Pt) ∙ (Pm ∙ Gi) ≈ Id n) × ((Pm ∙ Gi) ∙ (G ∙ Pt) ≈ Id M)
  transport δ G Gi C fac GGi GiG = d , r1 , r2
    where
    r1 : (G ∙ Pt) ∙ (Pm ∙ Gi) ≈ _
    r1 = ≈-trans (∙-assoc G Pt (Pm ∙ Gi)) (≈-trans (∙-congʳ G (K Gi)) GGi)
    r2 : (Pm ∙ Gi) ∙ (G ∙ Pt) ≈ _
    r2 = ≈-trans (∙-assoc Pm Gi (G ∙ Pt)) (≈-trans (∙-congʳ Pm (≈-trans (≈-sym (∙-assoc Gi G Pt))
      (≈-trans (∙-congˡ Pt GiG) (Id-left Pt)))) PmPt)
    e1 : (Pm ∙ (C ∙ Pt)) ∙ (Pm ∙ Gi) ≈ Pm ∙ (C ∙ Gi)
    e1 = ≈-trans (∙-assoc Pm (C ∙ Pt) (Pm ∙ Gi)) (∙-congʳ Pm (≈-trans (∙-assoc C Pt (Pm ∙ Gi)) (∙-congʳ C (K Gi))))
    d : δ ≈ (G ∙ Pt) ∙ ((Pm ∙ (C ∙ Pt)) ∙ (Pm ∙ Gi))
    d = ≈-trans fac (≈-sym (≈-trans (∙-congʳ (G ∙ Pt) e1)
      (≈-trans (∙-assoc G Pt (Pm ∙ (C ∙ Gi))) (∙-congʳ G (K (C ∙ Gi))))))
