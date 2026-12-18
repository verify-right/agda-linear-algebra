{-# OPTIONS --safe --without-K #-}
-- Full-rank factorizations of a matrix differ by GL_r (atg_11_2 §2 B).
--
-- Let A = U·V = U′·V′ with U, U′ : m × r having left inverses and V′ : r × n having a right inverse. Then G = V·S′
-- (S′ a right inverse of V′) is invertible with U′ = U·G and V′ = G⁻¹·V (`factorization-change`). The action
-- (U, V) ↦ (U·G, G⁻¹·V) is free: U·G = U·G′ implies G = G′ (`G-unique`). Hence the full-rank factorizations of A form a
-- GL_r-torsor, which is the algebraic content of N(m,n,r)·|GL_r| = ∏(qᵐ − qⁱ)·∏(qⁿ − qⁱ) (the division-free count itself is
-- `RankCountClosed.closed`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FactorizationTorsor {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-cong; rank≤columns; rank-identity)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import LinearAlgebra.GeneralLinear isField inverse nontrivial using (Invertible; rank⇒invertible)

-- A left inverse of a square matrix makes it invertible (stated for variables, so no sums are unfolded).
left-inverse⇒invertible : ∀ {r} (K G : Matrix r r) → K ∙ G ≈ Id r → Invertible G
left-inverse⇒invertible {r} K G KG = rank⇒invertible G (NP.≤-antisym (rank≤columns G)
  (NP.≤-trans (NP.≤-reflexive (sym (rank-identity r))) (NP.≤-trans (NP.≤-reflexive (rank-cong (≈-sym KG))) (rank-product K G))))

module _ {m n r} (A : Matrix m n) (U U′ : Matrix m r) (V V′ : Matrix r n)
  (UV : U ∙ V ≈ A) (U′V′ : U′ ∙ V′ ≈ A)
  (L′ : Matrix r m) (L′U′ : L′ ∙ U′ ≈ Id r) (S′ : Matrix n r) (V′S′ : V′ ∙ S′ ≈ Id r) where

  G : Matrix r r
  G = V ∙ S′

  private
    s1 : U′ ≈ U′ ∙ (V′ ∙ S′)
    s1 = ≈-trans (≈-sym (Id-right U′)) (∙-congʳ U′ (≈-sym V′S′))
    s2 : U′ ∙ (V′ ∙ S′) ≈ (U′ ∙ V′) ∙ S′
    s2 = ≈-sym (∙-assoc U′ V′ S′)
    s3 : (U′ ∙ V′) ∙ S′ ≈ (U ∙ V) ∙ S′
    s3 = ∙-congˡ S′ (≈-trans U′V′ (≈-sym UV))
    s4 : (U ∙ V) ∙ S′ ≈ U ∙ G
    s4 = ∙-assoc U V S′

  -- U′ = U·G.
  U′≈UG : U′ ≈ U ∙ G
  U′≈UG = ≈-trans s1 (≈-trans s2 (≈-trans s3 s4))

  private
    k1 : (L′ ∙ U) ∙ G ≈ L′ ∙ (U ∙ G)
    k1 = ∙-assoc L′ U G
    k2 : L′ ∙ (U ∙ G) ≈ L′ ∙ (U′ ∙ (V′ ∙ S′))
    k2 = ∙-congʳ L′ (≈-trans (≈-sym U′≈UG) s1)
    k3 : L′ ∙ (U′ ∙ (V′ ∙ S′)) ≈ (L′ ∙ U′) ∙ (V′ ∙ S′)
    k3 = ≈-sym (∙-assoc L′ U′ (V′ ∙ S′))
    k4 : (L′ ∙ U′) ∙ (V′ ∙ S′) ≈ Id r ∙ Id r
    k4 = ≈-trans (∙-congˡ (V′ ∙ S′) L′U′) (∙-congʳ (Id r) V′S′)

  -- K·G = I for K = L′·U.
  KG : (L′ ∙ U) ∙ G ≈ Id r
  KG = ≈-trans k1 (≈-trans k2 (≈-trans k3 (≈-trans k4 (Id-left (Id r)))))

  G-invertible : Invertible G
  G-invertible = left-inverse⇒invertible (L′ ∙ U) G KG

  -- V′ = G⁻¹·V.
  factorization-change : ∃ λ (H : Matrix r r) → (G ∙ H ≈ Id r) × (H ∙ G ≈ Id r) × (V′ ≈ H ∙ V) × (U′ ≈ U ∙ G)
  factorization-change = H , GH , HG , V′≈HV , U′≈UG
    where
    H : Matrix r r
    H = proj₁ G-invertible
    GH : G ∙ H ≈ Id r
    GH = proj₁ (proj₂ G-invertible)
    HG : H ∙ G ≈ Id r
    HG = proj₂ (proj₂ G-invertible)
    h1 : L′ ∙ U ≈ (L′ ∙ U) ∙ Id r
    h1 = ≈-sym (Id-right (L′ ∙ U))
    h2 : (L′ ∙ U) ∙ Id r ≈ (L′ ∙ U) ∙ (G ∙ H)
    h2 = ∙-congʳ (L′ ∙ U) (≈-sym GH)
    h3 : (L′ ∙ U) ∙ (G ∙ H) ≈ ((L′ ∙ U) ∙ G) ∙ H
    h3 = ≈-sym (∙-assoc (L′ ∙ U) G H)
    h4 : ((L′ ∙ U) ∙ G) ∙ H ≈ H
    h4 = ≈-trans (∙-congˡ H KG) (Id-left H)
    K≈H : L′ ∙ U ≈ H
    K≈H = ≈-trans h1 (≈-trans h2 (≈-trans h3 h4))
    v1 : V′ ≈ (L′ ∙ U′) ∙ V′
    v1 = ≈-sym (≈-trans (∙-congˡ V′ L′U′) (Id-left V′))
    v2 : (L′ ∙ U′) ∙ V′ ≈ L′ ∙ (U′ ∙ V′)
    v2 = ∙-assoc L′ U′ V′
    v3 : L′ ∙ (U′ ∙ V′) ≈ L′ ∙ (U ∙ V)
    v3 = ∙-congʳ L′ (≈-trans U′V′ (≈-sym UV))
    v4 : L′ ∙ (U ∙ V) ≈ (L′ ∙ U) ∙ V
    v4 = ≈-sym (∙-assoc L′ U V)
    V′≈HV : V′ ≈ H ∙ V
    V′≈HV = ≈-trans v1 (≈-trans v2 (≈-trans v3 (≈-trans v4 (∙-congˡ V K≈H))))

-- The action is free: with a left inverse L of U, U·G₁ = U·G₂ implies G₁ = G₂.
G-unique : ∀ {m r k} (U : Matrix m r) (L : Matrix r m) → L ∙ U ≈ Id r → (G₁ G₂ : Matrix r k) → U ∙ G₁ ≈ U ∙ G₂ → G₁ ≈ G₂
G-unique U L LU G₁ G₂ e = ≈-trans (≈-sym (Id-left G₁)) (≈-trans (∙-congˡ G₁ (≈-sym LU)) (≈-trans (∙-assoc L U G₁)
  (≈-trans (∙-congʳ L e) (≈-trans (≈-sym (∙-assoc L U G₂)) (≈-trans (∙-congˡ G₂ LU) (Id-left G₂))))))
