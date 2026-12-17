{-# OPTIONS --safe --without-K #-}
-- Conditional information of linear observations over 𝔽_q, in q-ary symbols, without logarithms.
-- For X uniform on 𝔽_q^n and observations AX, BX, the values of AX compatible with a fixed value of BX form a
-- coset of A(ker B) = im (A·K_B), so H_q(AX | BX) = log_q |im (A·K_B)|. `observation-count` states
--   q^(rank B) · |im (A·K_B)| = q^(rank [A;B]),
-- i.e. H_q(AX | BX) = rank [A;B] − rank B, from `ImageCount.Fibres.image-count` and `RankPreimage.rel-kernel`.
-- Reference: standard; exact source citation still to be added. The entropy reading is not formalized here;
-- this module proves the counting identity.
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

open import Data.Nat.Base using (_*_; _^_)
open import Data.Nat.Properties using (^-distribˡ-+-*)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Fibres)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rel-kernel)

observation-count : ∀ {a b n} (A : Matrix a n) (B : Matrix b n) →
  q ^ Solve.rank B * Fibres.image (A ∙ K B) ≡ q ^ Solve.rank (stackM A B)
observation-count A B = trans (cong (q ^ Solve.rank B *_) (Fibres.image-count (A ∙ K B)))
  (trans (sym (^-distribˡ-+-* q (Solve.rank B) (Solve.rank (A ∙ K B)))) (cong (q ^_) (sym (rel-kernel A B))))
