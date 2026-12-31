{-# OPTIONS --safe --without-K #-}
-- Points of a Frobenius-stable subset, enumerated as Fin m.
--
-- Let φ be a bijection of Fin Q (inverse ψ) and S = {x | p x} a decidable
-- subset with p (φ x) = p x. Examples: Q = |F_{qⁿ}|² and S the points of an
-- affine plane curve over F_q, with φ the q-power Frobenius on coordinates.
--   * `size p`, `to`, `from`: S is enumerated by Fin (size p)
--     (`to-from`, `from-to`), and Σ_{i < size p} g(to i) = Σ_{x ∈ S} g x
--     (`sum-to`);
--   * `σ` : Permutation (size p) (size p) is φ restricted to S, so
--     `NumberTheory.FrobeniusSet σ` applies;
--   * `count n` = #{x ∈ S | φⁿ x = x} equals `FrobeniusSet.N σ n`
--     (`count≡N`);
--   * `count-divisors`: count n = Σ_{d∣n} d · B d for n ≥ 1, where B d is
--     the number of φ-orbits of size d in S (closed points of degree d),
--     and `orbits-recover` computes B n from count 1, …, count n.
-- When φ is the q-power Frobenius of F_{qⁿ}, φ^k x = x says that x lies in
-- the fixed field of φ^k; identifying that fixed field with F_{q^k} is a
-- separate statement (`LinearAlgebra.FiniteFieldTower`).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 3.25 (the same divisor-sum count for monic irreducibles);
--   W. M. Schmidt, Equations over Finite Fields, 2nd ed., 2004, Chapter II
--   (points of curves over F_{qⁿ} and closed points).
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; T)
open import Relation.Binary.PropositionalEquality using (_≡_)
module NumberTheory.ExtensionPoints where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Data.Fin.Permutation using (Permutation; permutation; _⟨$⟩ʳ_)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Bool.Properties using (T-irrelevant)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum; sum-cong-≋)

------------------------------------------------------------------------
-- Enumerating a decidable subset of Fin Q.

private
  step : Bool → ℕ → ℕ
  step true  m = suc m
  step false m = m

size : ∀ {Q} → (Fin Q → Bool) → ℕ
size {zero}  p = 0
size {suc Q} p = step (p F.zero) (size (p ∘ F.suc))

private
  toS : ∀ {Q} b m → (Fin m → Fin Q) → Fin (step b m) → Fin (suc Q)
  toS true  m g F.zero    = F.zero
  toS true  m g (F.suc i) = F.suc (g i)
  toS false m g i         = F.suc (g i)

to : ∀ {Q} (p : Fin Q → Bool) → Fin (size p) → Fin Q
to {suc Q} p = toS (p F.zero) (size (p ∘ F.suc)) (to (p ∘ F.suc))

to-T : ∀ {Q} (p : Fin Q → Bool) i → T (p (to p i))
to-T {suc Q} p = go (p F.zero) refl
  where
  go : ∀ b (e : p F.zero ≡ b) (i : Fin (step b (size (p ∘ F.suc)))) →
    T (p (toS b (size (p ∘ F.suc)) (to (p ∘ F.suc)) i))
  go true  e F.zero    = subst T (sym e) tt
  go true  e (F.suc i) = to-T (p ∘ F.suc) i
  go false e i         = to-T (p ∘ F.suc) i

from : ∀ {Q} (p : Fin Q → Bool) x → T (p x) → Fin (size p)

private
  fromS : ∀ {Q} (p : Fin (suc Q) → Bool) b → p F.zero ≡ b →
    ∀ x → T (p x) → Fin (step b (size (p ∘ F.suc)))
  fromS p true  e F.zero    t = F.zero
  fromS p true  e (F.suc x) t = F.suc (from (p ∘ F.suc) x t)
  fromS p false e F.zero    t = ⊥-elim (subst T e t)
  fromS p false e (F.suc x) t = from (p ∘ F.suc) x t

from {suc Q} p = fromS p (p F.zero) refl

to-from : ∀ {Q} (p : Fin Q → Bool) x t → to p (from p x t) ≡ x
to-from {suc Q} p = go (p F.zero) refl
  where
  go : ∀ b (e : p F.zero ≡ b) x t →
    toS b (size (p ∘ F.suc)) (to (p ∘ F.suc)) (fromS p b e x t) ≡ x
  go true  e F.zero    t = refl
  go true  e (F.suc x) t = cong F.suc (to-from (p ∘ F.suc) x t)
  go false e F.zero    t = ⊥-elim (subst T e t)
  go false e (F.suc x) t = cong F.suc (to-from (p ∘ F.suc) x t)

from-to : ∀ {Q} (p : Fin Q → Bool) i t → from p (to p i) t ≡ i
from-to {suc Q} p = go (p F.zero) refl
  where
  go : ∀ b (e : p F.zero ≡ b) i t →
    fromS p b e (toS b (size (p ∘ F.suc)) (to (p ∘ F.suc)) i) t ≡ i
  go true  e F.zero    t = refl
  go true  e (F.suc i) t = cong F.suc (from-to (p ∘ F.suc) i t)
  go false e i         t = from-to (p ∘ F.suc) i t

-- Proofs of T b are unique, so `from` ignores its proof argument.
from-cong : ∀ {Q} (p : Fin Q → Bool) {x y} → x ≡ y → ∀ t t′ → from p x t ≡ from p y t′
from-cong p refl t t′ = cong (from p _) (T-irrelevant t t′)

to-injective : ∀ {Q} (p : Fin Q → Bool) {i j} → to p i ≡ to p j → i ≡ j
to-injective p {i} {j} e = trans (sym (from-to p i (to-T p i)))
  (trans (from-cong p e (to-T p i) (to-T p j)) (from-to p j (to-T p j)))

-- Σ_{i < size p} g(to i) = Σ_{x < Q, p x} g x.
sum-to : ∀ {Q} (p : Fin Q → Bool) (g : Fin Q → ℕ) →
  sum {size p} (g ∘ to p) ≡ sum {Q} (λ x → if p x then g x else 0)
sum-to {zero}  p g = refl
sum-to {suc Q} p g = go (p F.zero)
  where
  rest = sum-to (p ∘ F.suc) (g ∘ F.suc)
  go : ∀ b → sum {step b (size (p ∘ F.suc))} (g ∘ toS b (size (p ∘ F.suc)) (to (p ∘ F.suc)))
    ≡ (if b then g F.zero else 0) + sum (λ x → if p (F.suc x) then g (F.suc x) else 0)
  go true  = cong (g F.zero +_) rest
  go false = rest

------------------------------------------------------------------------
-- A stable subset of a finite set with a bijection.

module Stable {Q : ℕ} (φ ψ : Fin Q → Fin Q)
  (φψ : ∀ x → φ (ψ x) ≡ x) (ψφ : ∀ x → ψ (φ x) ≡ x)
  (p : Fin Q → Bool) (stable : ∀ x → p (φ x) ≡ p x) where

  stable-ψ : ∀ x → p (ψ x) ≡ p x
  stable-ψ x = trans (sym (stable (ψ x))) (cong p (φψ x))

  m : ℕ
  m = size p

  private
    s′ t′ : Fin m → Fin m
    s′ i = from p (φ (to p i)) (subst T (sym (stable (to p i))) (to-T p i))
    t′ i = from p (ψ (to p i)) (subst T (sym (stable-ψ (to p i))) (to-T p i))

    to-s′ : ∀ i → to p (s′ i) ≡ φ (to p i)
    to-s′ i = to-from p _ _
    to-t′ : ∀ i → to p (t′ i) ≡ ψ (to p i)
    to-t′ i = to-from p _ _

  -- φ restricted to S.
  σ : Permutation m m
  σ = permutation s′ t′
    (λ i → to-injective p (trans (to-s′ (t′ i)) (trans (cong φ (to-t′ i)) (φψ (to p i)))))
    (λ i → to-injective p (trans (to-t′ (s′ i)) (trans (cong ψ (to-s′ i)) (ψφ (to p i)))))

  open import NumberTheory.FrobeniusSet σ public using (iter; N; B; ι; fixed-count)
  open import NumberTheory.DivisorMobius using (divisorSum; recover; recover-correct)

  φ^ : ℕ → Fin Q → Fin Q
  φ^ zero    x = x
  φ^ (suc k) x = φ (φ^ k x)

  to-iter : ∀ k i → to p (iter k i) ≡ φ^ k (to p i)
  to-iter zero    i = refl
  to-iter (suc k) i = trans (to-s′ (iter k i)) (cong φ (to-iter k i))

  -- Points of S fixed by φⁿ.
  count : ℕ → ℕ
  count n = sum {Q} (λ x → if p x then ι (φ^ n x FP.≟ x) else 0)

  private
    ι-cong : ∀ {A B : Set} → (A → B) → (B → A) → (a : Dec A) (b : Dec B) → ι a ≡ ι b
    ι-cong f g (yes _) (yes _) = refl
    ι-cong f g (yes a) (no ¬b) = ⊥-elim (¬b (f a))
    ι-cong f g (no ¬a) (yes b) = ⊥-elim (¬a (g b))
    ι-cong f g (no _)  (no _)  = refl

  count≡N : ∀ n → N n ≡ count n
  count≡N n = trans (sum-cong-≋ {m} λ i → ι-cong
      (λ e → trans (sym (to-iter n i)) (cong (to p) e))
      (λ e → to-injective p (trans (to-iter n i) e))
      (iter n i FP.≟ i) (φ^ n (to p i) FP.≟ to p i))
    (sum-to p (λ x → ι (φ^ n x FP.≟ x)))

  -- N_n = Σ_{d∣n} d · B_d.
  count-divisors : ∀ n → 1 ≤ n → count n ≡ divisorSum n (λ d → d * B d)
  count-divisors n 1≤n = trans (sym (count≡N n)) (fixed-count n 1≤n)

  -- B_n is determined by count 1, …, count n.
  orbits-recover : ∀ n → 1 ≤ n → recover count n ≡ B n
  orbits-recover = recover-correct count B count-divisors
