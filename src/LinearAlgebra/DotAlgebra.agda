{-# OPTIONS --safe --without-K #-}
-- Linearity of the dot product over sums and differences of rows.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.DotAlgebra {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Row; Field; dot; dot-cong; dot-add)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open CommutativeRing Field using (_+_; _*_; -_; 0#; +-identityˡ; -‿inverseʳ; zeroʳ)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

dot-+ʳ : ∀ {n} (r x y : Row n) → dot r (λ a → x a + y a) ≡ dot r x + dot r y
dot-+ʳ r x y = trans (dot-sym r _) (trans (dot-add x y r) (cong₂ _+_ (dot-sym x r) (dot-sym y r)))

dot-zeroʳ : ∀ {n} (r x : Row n) → (∀ i → x i ≡ 0#) → dot r x ≡ 0#
dot-zeroʳ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (r i *_) (z i)) (zeroʳ (r i)))) (sum-zero n)

-- dot r (−y) = −dot r y.
dot-neg : ∀ {n} (r y : Row n) → dot r (λ a → - y a) ≡ - dot r y
dot-neg r y = trans (solve 2 (λ A B → B := (A :+ B) :+ :- A) refl (dot r y) (dot r (λ a → - y a)))
  (trans (cong (λ t → t + - dot r y) sums0) (+-identityˡ _))
  where
  sums0 : dot r y + dot r (λ a → - y a) ≡ 0#
  sums0 = trans (sym (dot-+ʳ r y (λ a → - y a))) (dot-zeroʳ r _ (λ a → -‿inverseʳ (y a)))

dot-sub : ∀ {n} (r x y : Row n) → dot r (λ a → x a + - y a) ≡ dot r x + - dot r y
dot-sub r x y = trans (dot-+ʳ r x (λ a → - y a)) (cong (dot r x +_) (dot-neg r y))

dot-sub′ : ∀ {n} (x y z : Row n) → dot (λ a → x a + - y a) z ≡ dot x z + - dot y z
dot-sub′ x y z = trans (dot-sym _ z) (trans (dot-sub z x y) (cong₂ _+_ (dot-sym z x) (cong -_ (dot-sym z y))))
