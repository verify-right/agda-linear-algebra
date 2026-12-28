{-# OPTIONS --safe --without-K #-}
-- Sufficiency for restriction of integer diagonal matrices.
--
-- If σ : Fin m → Fin n is injective and b(σ i) ≤ aᵢ, then diag(p^aᵢ) = L · diag(p^bⱼ) · R with
--   L i j = [j = σ i] · p^(aᵢ − bⱼ),   R j i = [σ i = j].
-- (An injection with b∘σ ≤ a is what a divisibility matching `Arithmetic.HallGeneral._⇝′_` provides.)
-- Together with `Arithmetic.DiagonalNecessity` this gives, for diagonal integer matrices with entries
-- p^a and p^b, an exact criterion: T restricts from Q iff such a σ exists iff #{aᵢ<k} ≤ #{bⱼ<k} for all k.
module Arithmetic.DiagonalSufficiency where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _∸_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Arithmetic.DiagonalNecessity using (pw; T; sum-single)

module _ (p : ℕ) {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) (σ : Fin m → Fin n)
         (inj : ∀ {i i′} → σ i ≡ σ i′ → i ≡ i′) (dec : ∀ i → b (σ i) ≤ a i) where

  -- c if x = y, else 0.
  when≡ : Fin n → Fin n → ℤ → ℤ
  when≡ x y c with x ≟ y
  ... | yes _ = c
  ... | no _ = + 0

  when-same : ∀ x c → when≡ x x c ≡ c
  when-same x c with x ≟ x
  ... | yes _ = refl
  ... | no ¬e = ⊥-elim (¬e refl)

  when-diff : ∀ x y c → x ≢ y → when≡ x y c ≡ + 0
  when-diff x y c ne with x ≟ y
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  L : Matrix m n
  L i j = when≡ (σ i) j (pw p (a i ∸ b j))

  R : Matrix n m
  R j i = when≡ (σ i) j (+ 1)

  -- Only j = σ i contributes to row i.
  row : ∀ i i′ → T p b L R i i′ ≡ pw p (a i ∸ b (σ i)) ℤ.* (pw p (b (σ i)) ℤ.* when≡ (σ i′) (σ i) (+ 1))
  row i i′ = trans (sum-single (σ i) _ off) (cong (λ z → z ℤ.* (pw p (b (σ i)) ℤ.* when≡ (σ i′) (σ i) (+ 1))) (when-same (σ i) (pw p (a i ∸ b (σ i)))))
    where
    off : ∀ j → j ≢ σ i → L i j ℤ.* (pw p (b j) ℤ.* R j i′) ≡ + 0
    off j ne = trans (cong (λ z → z ℤ.* (pw p (b j) ℤ.* R j i′)) (when-diff (σ i) j (pw p (a i ∸ b j)) (λ e → ne (sym e)))) (ZP.*-zeroˡ (pw p (b j) ℤ.* R j i′))

  exponent : ∀ i → pw p (a i ∸ b (σ i)) ℤ.* pw p (b (σ i)) ≡ pw p (a i)
  exponent i = trans (sym (ZP.pos-* (p ^ (a i ∸ b (σ i))) (p ^ b (σ i)))) (cong +_ (trans (sym (NP.^-distribˡ-+-* p (a i ∸ b (σ i)) (b (σ i)))) (cong (p ^_) (NP.m∸n+n≡m (dec i)))))

  diagonal : ∀ i → T p b L R i i ≡ pw p (a i)
  diagonal i = trans (row i i) (trans (cong (λ z → pw p (a i ∸ b (σ i)) ℤ.* (pw p (b (σ i)) ℤ.* z)) (when-same (σ i) (+ 1)))
    (trans (cong (λ z → pw p (a i ∸ b (σ i)) ℤ.* z) (ZP.*-identityʳ _)) (exponent i)))

  off-diagonal : ∀ i i′ → i ≢ i′ → T p b L R i i′ ≡ + 0
  off-diagonal i i′ ne = trans (row i i′) (trans (cong (λ z → pw p (a i ∸ b (σ i)) ℤ.* (pw p (b (σ i)) ℤ.* z)) (when-diff (σ i′) (σ i) (+ 1) (λ e → ne (sym (inj e)))))
    (trans (cong (λ z → pw p (a i ∸ b (σ i)) ℤ.* z) (ZP.*-zeroʳ (pw p (b (σ i))))) (ZP.*-zeroʳ (pw p (a i ∸ b (σ i))))))
