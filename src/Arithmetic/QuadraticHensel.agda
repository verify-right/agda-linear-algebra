{-# OPTIONS --safe --without-K #-}
-- Hensel lifting of a square root of d modulo p to a `Root` (p-adic square root).
--
-- Let r² ≡ d (mod p) and t with 2·r·t ≡ 1 (mod p). Put ρ₀ = r and ρₖ₊₁ = ρₖ − t·(ρₖ² − d). Then
-- pᵏ⁺¹ ∣ ρₖ² − d and pᵏ⁺¹ ∣ ρₖ₊₁ − ρₖ (`hensel-root`).
-- Step: with f = ρ² − d and ρ′ = ρ − t·f, f(ρ′) = f·(1 − 2ρt) + t²f². If ρ ≡ r (mod p) then p ∣ 1 − 2ρt,
-- so pʲ⁺¹ ∣ f(ρ′) whenever pʲ ∣ f and j ≥ 1.
-- Reference: Neukirch, Algebraic Number Theory, Ch. II, Prop. 4.6 (Hensel's lemma); here the Newton step with a fixed derivative inverse.
module Arithmetic.QuadraticHensel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n; ∣n⇒∣m*n; ∣ᵤ⇒∣)
import Data.Nat.Divisibility as ND
open import Data.Product.Base using (_,_; _×_; proj₁)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticSplitPrime using (Root; ρ; pw; module Local)

private
  mul-∣ : ∀ {a b x y} → a ∣ x → b ∣ y → (a * b) ∣ (x * y)
  mul-∣ {a} {b} (divides u refl) (divides v refl) = divides (u * v) (go u a v b)
    where go : ∀ u a v b → (u * a) * (v * b) ≡ (u * v) * (a * b)
          go = solve-∀

module _ (d : ℤ) (q : ℕ) (r t : ℤ) (hr : + base q ∣ r * r - d) (ht : + base q ∣ (+ 1) - (+ 2) * r * t) where

  open Local q using (pw-mono)

  f : ℤ → ℤ
  f x = x * x - d

  step : ℤ → ℤ
  step x = x - t * f x

  ρ′ : ℕ → ℤ
  ρ′ zero = r
  ρ′ (suc k) = step (ρ′ k)

  private
    b : ℤ
    b = + base q

    pw-suc : ∀ j → pw q (suc j) ≡ b * pw q j
    pw-suc j = ZP.pos-* (base q) (base q ^ j)

    pw-+ : ∀ i j → pw q (i ℕ.+ j) ≡ pw q i * pw q j
    pw-+ i j = P.trans (P.cong +_ (NP.^-distribˡ-+-* (base q) i j)) (ZP.pos-* (base q ^ i) (base q ^ j))

    pw-1 : pw q 1 ≡ b
    pw-1 = P.cong +_ (NP.*-identityʳ (base q))

    newton : ∀ x → f (step x) ≡ f x * ((+ 1) - (+ 2) * x * t) + (t * t) * (f x * f x)
    newton x = go x t d
      where go : ∀ x t d → (x - t * (x * x - d)) * (x - t * (x * x - d)) - d
                   ≡ (x * x - d) * ((+ 1) - (+ 2) * x * t) + (t * t) * ((x * x - d) * (x * x - d))
            go = solve-∀

    unit-split : ∀ x → (+ 1) - (+ 2) * x * t ≡ ((+ 1) - (+ 2) * r * t) - ((+ 2) * t) * (x - r)
    unit-split x = go x r t
      where go : ∀ x r t → (+ 1) - (+ 2) * x * t ≡ ((+ 1) - (+ 2) * r * t) - ((+ 2) * t) * (x - r)
            go = solve-∀

    gain : ∀ i x → pw q (suc i) ∣ f x → b ∣ x - r → pw q (suc (suc i)) ∣ f (step x)
    gain i x hf hx = P.subst (pw q (suc (suc i)) ∣_) (P.sym (newton x)) (∣m∣n⇒∣m+n first second)
      where
      unit-div : b ∣ (+ 1) - (+ 2) * x * t
      unit-div = P.subst (b ∣_) (P.sym (unit-split x)) (∣m∣n⇒∣m-n ht (∣n⇒∣m*n ((+ 2) * t) hx))
      first : pw q (suc (suc i)) ∣ f x * ((+ 1) - (+ 2) * x * t)
      first = P.subst (_∣ _) (P.trans (ZP.*-comm (pw q (suc i)) b) (P.sym (pw-suc (suc i)))) (mul-∣ hf unit-div)
      second : pw q (suc (suc i)) ∣ (t * t) * (f x * f x)
      second = ∣n⇒∣m*n (t * t) (∣-trans (pw-mono (ℕ.s≤s (NP.m≤n+m (suc i) i))) (P.subst (_∣ _) (P.sym (pw-+ (suc i) (suc i))) (mul-∣ hf hf)))

    inv : ∀ k → pw q (suc k) ∣ f (ρ′ k) × b ∣ ρ′ k - r
    inv zero = P.subst (λ z → z ∣ f r) (P.sym pw-1) hr , divides (+ 0) (P.trans (ZP.+-inverseʳ r) (P.sym (ZP.*-zeroˡ b)))
    inv (suc k) with inv k
    ... | hf , hx = gain k (ρ′ k) hf hx , P.subst (b ∣_) (P.sym (lem (ρ′ k) r t d)) (∣m∣n⇒∣m-n hx (∣n⇒∣m*n t b|f))
      where
      b|f : b ∣ f (ρ′ k)
      b|f = P.subst (λ z → z ∣ f (ρ′ k)) pw-1 (∣-trans (pw-mono {1} {suc k} (ℕ.s≤s ℕ.z≤n)) hf)
      lem : ∀ x r t d → (x - t * (x * x - d)) - r ≡ (x - r) - t * (x * x - d)
      lem = solve-∀

  -- A p-adic square root of d, from a square root modulo p with invertible derivative.
  hensel-root : Root d q
  hensel-root = record
    { ρ = ρ′
    ; square = λ k → ∣-trans (pw-mono (NP.n≤1+n k)) (proj₁ (inv k))
    ; cohere = λ k → P.subst (pw q k ∣_) (P.sym (lem (ρ′ k) t d)) (∣n⇒∣m*n (- t) (∣-trans (pw-mono (NP.n≤1+n k)) (proj₁ (inv k))))
    }
    where
    lem : ∀ x t d → (x - t * (x * x - d)) - x ≡ (- t) * (x * x - d)
    lem = solve-∀
