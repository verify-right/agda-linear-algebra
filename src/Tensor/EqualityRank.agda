{-# OPTIONS --safe --without-K #-}
-- Rank of the "same class" tensor. For π : Index ds → Fin n and
-- ρ : Index es → Fin n, the tensor
--   E(x ++ y) = Σ_{q<n} [π x = q]·[ρ y = q]
-- is the 0/1 indicator of π x = ρ y. It has a factorization of length n
-- (`equality-factor`). If π and ρ have sections u, v (π(u k) = k,
-- ρ(v k) = k) then every factorization has length ≥ n
-- (`equality-lower`), so the flattening rank is exactly n.
-- This is the finite-set core of the code-cut formula: the indicator of a
-- subgroup C ≤ A × B equals [π a = ρ b] with π, ρ the quotient maps onto
-- the common quotient Q ≅ A_C/K_A ≅ B_C/K_B, hence has rank |Q|.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.EqualityRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_)
open import Level using (0ℓ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.InnerDimension isField inverse nontrivial using (identity-factor-≤)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Tensor.Finite (CommutativeRing.commutativeSemiring Fld) hiding (Matrix)
open import Tensor.Product (CommutativeRing.commutativeSemiring Fld) using () renaming (⊗ to ⊗ᵗ)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld)
open CommutativeRing Fld using (_*_; _+_)

open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-row)
open import Tensor.CutLowerBound isField inverse nontrivial using (lower-bound; cat; ⊗-cat)

module _ {ds es} {n : ℕ} (π : Index ds → Fin n) (ρ : Index es → Fin n) where

  Lq : Fin n → Tensor ds
  Lq q i = Id n (π i) q

  Rq : Fin n → Tensor es
  Rq q j = Id n q (ρ j)

  E : Tensor (ds ++ es)
  E x = sum {n} (λ q → ⊗ᵗ {ds} {es} (Lq q) (Rq q) x)

  equality-factor : Factor {ds} {es} n E
  equality-factor = factor Lq Rq (λ x → refl)

  module _ (u : Fin n → Index ds) (v : Fin n → Index es)
           (πu : ∀ k → π (u k) ≡ k) (ρv : ∀ k → ρ (v k) ≡ k) where

    E-block : ∀ k l → E (cat (u k) (v l)) ≡ Id n k l
    E-block k l = trans
      (sum-cong-≋ {n} (λ q → ⊗-cat (Lq q) (Rq q) (u k) (v l)))
      (trans (sum-cong-≋ {n} (λ q → cong₂ _*_ (cong (λ z → Id n z q) (πu k)) (cong (Id n q) (ρv l))))
             (dot-row k (λ q → Id n q l)))

    equality-lower : ∀ {r} → Factor {ds} {es} r E → n ≤ r
    equality-lower F = lower-bound E u v E-block F
