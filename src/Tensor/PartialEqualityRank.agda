{-# OPTIONS --safe --without-K #-}
-- Rank of a partial same-class indicator. Labels are partial: π : Index ds → Maybe (Fin n),
-- ρ : Index es → Maybe (Fin n), where `nothing` marks an unsupported (isolated) index.
-- The tensor E = Σ_{q<n} [π x = just q]·[ρ y = just q] has coefficient
--   E(x ++ y) = 1 if π x = just p, ρ y = just p′ and p = p′, and 0 otherwise
-- (`E-coefficient`): unsupported indices contribute zero, so isolated rows and columns
-- of a relation do not inflate the rank. It has a factorization of length n, and if
-- π and ρ have sections u, v (π (u k) = just k, ρ (v k) = just k) every factorization
-- has length ≥ n: the flattening rank is exactly n.
-- Specialises `Tensor.EqualityRank` (total labels) to relations with isolated vertices.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.PartialEqualityRank {q : ℕ}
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
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst₂)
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
open CommutativeRing Fld using (_*_; _+_; 0#; zeroˡ; zeroʳ)

open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-row)
open import Tensor.CutLowerBound isField inverse nontrivial using (lower-bound; cat; ⊗-cat)


-- Indicator of a label: [m = just q].
ind : ∀ {n} → Maybe (Fin n) → Fin n → Fin q
ind nothing  q = 0#
ind (just p) q = Id _ p q

-- Indicator of a label on the right: [just q = m].
ind′ : ∀ {n} → Fin n → Maybe (Fin n) → Fin q
ind′ q nothing  = 0#
ind′ {n} q (just p) = Id n q p

module _ {ds es} {n : ℕ} (π : Index ds → Maybe (Fin n)) (ρ : Index es → Maybe (Fin n)) where

  Lq : Fin n → Tensor ds
  Lq q i = ind (π i) q

  Rq : Fin n → Tensor es
  Rq q j = ind′ q (ρ j)

  E : Tensor (ds ++ es)
  E x = sum {n} (λ q → ⊗ᵗ {ds} {es} (Lq q) (Rq q) x)

  equality-factor : Factor {ds} {es} n E
  equality-factor = factor Lq Rq (λ x → refl)

  -- The value on a concatenated index.
  agree : Maybe (Fin n) → Maybe (Fin n) → Fin q
  agree (just p) (just p′) = Id n p p′
  agree _ _ = 0#

  E-coefficient : ∀ i j → E (cat i j) ≡ agree (π i) (ρ j)
  E-coefficient i j = trans (sum-cong-≋ {n} (λ q → ⊗-cat (Lq q) (Rq q) i j)) (collapse (π i) (ρ j))
    where
    zeros : ∀ {f : Fin n → Fin q} → (∀ q → f q ≡ 0#) → sum {n} f ≡ 0#
    zeros z = trans (sum-cong-≋ {n} z) (sum-zero n)
    collapse : ∀ a b → sum {n} (λ q → ind a q * (ind′ q b)) ≡ agree a b
    collapse nothing  b = zeros (λ q → zeroˡ _)
    collapse (just p) nothing = zeros (λ q → zeroʳ _)
    collapse (just p) (just p′) = dot-row p (λ q → Id n q p′)

  module _ (u : Fin n → Index ds) (v : Fin n → Index es)
           (πu : ∀ k → π (u k) ≡ just k) (ρv : ∀ k → ρ (v k) ≡ just k) where

    E-block : ∀ k l → E (cat (u k) (v l)) ≡ Id n k l
    E-block k l = trans (E-coefficient (u k) (v l))
      (subst₂ (λ a b → agree a b ≡ Id n k l) (sym (πu k)) (sym (ρv l)) refl)

    equality-lower : ∀ {r} → Factor {ds} {es} r E → n ≤ r
    equality-lower F = lower-bound E u v E-block F
