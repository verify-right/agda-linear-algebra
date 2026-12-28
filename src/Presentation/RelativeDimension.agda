{-# OPTIONS --safe --without-K #-}
-- Relative dimension: for ker R_L ⊆ ker R_J, the coordinates of ker R_L inside ker R_J.
--
-- With K_J, S_J the kernel generators and coordinates of R_J (`LinearAlgebra.KernelBasis`), ker R_L corresponds to
-- ker M, M = R_L K_J, in the coordinates of ker R_J. The maps E = S_J K_L and D = S_L K_J parametrize ker M
-- (M E = 0, D E = 1, E D x = x on ker M), so nullity M = dim ker R_L (`nullity-M`, `LinearAlgebra.KernelDimension`)
-- and rank M = dim ker R_J − dim ker R_L (`rank-M`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.RelativeDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_+_; _∸_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; coordinates-of-generators; generators-span)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ∙-assoc)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
open CommutativeRing Field using (0#)

module _ {sL sJ n} (RL : Matrix sL n) (RJ : Matrix sJ n) (L≤J : ∀ v → Kernel RL v → Kernel RJ v) where
  private
    KJ = K RJ
    SJ = Coord RJ
    KL = K RL
    SL = Coord RL
    dJ = Solve.nullity RJ
    dL = Solve.nullity RL
    col : ∀ {a b} → Matrix a b → Fin b → Row a
    col X k l = X l k
    dot-congˡ : ∀ {k} {u v : Row k} (x : Row k) → (∀ j → u j ≡ v j) → dot u x ≡ dot v x
    dot-congˡ {u = u} {v} x e = trans (dot-sym u x) (trans (dot-cong x e) (dot-sym x v))

    -- K_J S_J fixes vectors of ker R_J; columns of K_L lie there.
    KL-in-J : ∀ k → Kernel RJ (col KL k)
    KL-in-J k = L≤J (col KL k) (λ i → kernel-generators RL i k)

  M : Matrix sL dJ
  M = RL ∙ KJ

  E : Matrix dJ dL
  E = SJ ∙ KL

  D : Matrix dL dJ
  D = SL ∙ KJ

  private
    -- (K_J (S_J v))_j = v_j for v ∈ ker R_J.
    KJSJ : ∀ v → Kernel RJ v → ∀ j → dot (KJ j) (λ i → dot (SJ i) v) ≡ v j
    KJSJ v kv j = generators-span RJ v kv j

    -- (R_L (K_J y))_i = (M y)_i.
    M-apply : ∀ y i → dot (M i) y ≡ dot (RL i) (λ l → dot (KJ l) y)
    M-apply y i = sym (dot-dot (RL i) KJ y)

  ME : ∀ i k → (M ∙ E) i k ≡ 0#
  ME i k = trans (M-apply (col E k) i)
    (trans (dot-cong (RL i) (λ l → KJSJ (col KL k) (KL-in-J k) l)) (kernel-generators RL i k))

  DE : ∀ i k → (D ∙ E) i k ≡ Id dL i k
  DE i k = trans (sym (dot-dot (SL i) KJ (col E k)))
      (trans (dot-cong (SL i) (λ l → KJSJ (col KL k) (KL-in-J k) l)) (coordinates-of-generators RL i k))

  span : ∀ x → Kernel M x → ∀ j → dot (E j) (λ i → dot (D i) x) ≡ x j
  span x kx j = trans (sym (dot-dot (SJ j) KL (λ i → dot (D i) x)))
    (trans (dot-cong (SJ j) (λ l → trans (dot-cong (KL l) (λ i → sym (dot-dot (SL i) KJ x)))
                                      (generators-span RL (λ l′ → dot (KJ l′) x) inL l)))
    (trans (dot-dot (SJ j) KJ x) (trans (dot-congˡ x (λ i → coordinates-of-generators RJ j i)) (dot-row j x))))
    where
    open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-row)
    inL : Kernel RL (λ l′ → dot (KJ l′) x)
    inL i = trans (sym (M-apply x i)) (kx i)

  nullity-M : Solve.nullity M ≡ dL
  nullity-M = kernel-nullity M E D ME DE span

  rank-M : Solve.rank M ≡ dJ ∸ dL
  rank-M = trans (sym (ℕP.m+n∸n≡m (Solve.rank M) (Solve.nullity M)))
    (trans (cong (_∸ Solve.nullity M) (Solve.rank-nullity M)) (cong (dJ ∸_) nullity-M))
