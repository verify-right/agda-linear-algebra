{-# OPTIONS --safe --without-K #-}
-- A complement block of ker R_L inside ker R_J (ker R_L ⊆ ker R_J), over a finite field.
--
-- With M = R_L K_J (`Presentation.RelativeDimension`) and the rank factorization of M (`Presentation.RowComplement`),
-- the block C = K_J S (n × r) has columns in ker R_J (`C-in-J`), r = dim J − dim L columns (`r-count`), and every
-- x ∈ ker R_J splits as x = l + C y with l ∈ ker R_L (`decompose`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.ComplementBlock {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (_∸_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization)
open import Presentation.Join isField inverse nontrivial using (dot-add-vec)
import Presentation.RelativeDimension isField inverse nontrivial as RD
import Presentation.RowComplement isField inverse nontrivial as RC
open CommutativeRing Field using (0#) renaming (_+_ to _⊞_)

module _ {sL sJ n} (RL : Matrix sL n) (RJ : Matrix sJ n) (L≤J : ∀ v → Kernel RL v → Kernel RJ v) where
  private
    KJ = K RJ
    SJ = Coord RJ
    M = RD.M RL RJ L≤J
    module F = Factorization M

  r : ℕ
  r = F.r

  C : Matrix n r
  C = KJ ∙ F.S

  r-count : r ≡ Solve.nullity RJ ∸ Solve.nullity RL
  r-count = trans F.rank-r (RD.rank-M RL RJ L≤J)

  C-in-J : ∀ y → Kernel RJ (RC.apply C y)
  C-in-J y i = trans (dot-cong (RJ i) (λ l → sym (dot-dot (KJ l) F.S y)))
    (trans (dot-dot (RJ i) KJ (RC.apply F.S y)) (Presentation.Image.dot-zeroRow isField inverse nontrivial _ _ (λ k → kernel-generators RJ i k)))
    where import Presentation.Image

  decompose : ∀ x → Kernel RJ x → Σ[ l ∈ Row n ] Σ[ y ∈ Row r ] (Kernel RL l × (∀ j → x j ≡ l j ⊞ RC.apply C y j))
  decompose x kx = l , y , kl , sum
    where
    c = RC.apply SJ x
    y = RC.apply F.R c
    l = RC.apply KJ (RC.part M c)
    kl : Kernel RL l
    kl i = trans (dot-dot (RL i) KJ (RC.part M c)) (RC.split-kernel M c i)
    sum : ∀ j → x j ≡ l j ⊞ RC.apply C y j
    sum j = trans (sym (generators-span RJ x kx j))
      (trans (dot-cong (KJ j) (λ i → sym (RC.part+ M c i)))
        (trans (dot-add-vec (KJ j) (RC.part M c) _) (cong (l j ⊞_) (dot-dot (KJ j) F.S y))))
