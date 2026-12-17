{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base as Nat using (ℕ; zero; suc; s≤s)
open import Data.Nat.Primality using (Prime)
module FermatBasis (q : ℕ) (prime : Prime (suc (suc q))) where

import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_; -_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.IntegerFermat q prime using (p; fermat)
open import Arithmetic.GhostLift using (zpow)
private R = Z.+-*-commutativeRing
open import Polynomial.ListRing R using (Poly; X; const; _*ₚ_; _+ₚ_; -ₚ_; coeff; coeff-+; coeff-neg; eval; eval-+; eval-neg; eval-*; eval-const)
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.MixedRadixBasis R using (Monic; Monic-X; Monic-one; Monic-Xpow; Monic-deg)

block : ℕ → Poly
block zero = const (+ 1)
block (suc k) = (pow X p *ₚ block k) +ₚ (-ₚ (X *ₚ block k))

monic : ∀ k → Monic (k Nat.* p) (block k)
monic zero = Monic-one
monic (suc k) = record
  { below = λ i h → trans (drop i (NP.≤-trans (NP.n≤1+n _) h)) (Monic.below high i h)
  ; top = trans (drop _ NP.≤-refl) (Monic.top high) }
  where
  high = Monic-Xpow p (monic k)
  low = Monic-X (monic k)
  drop : ∀ i → p Nat.+ k Nat.* p Nat.≤ i →
    coeff (block (suc k)) i ≡ coeff (pow X p *ₚ block k) i
  drop i h = trans (coeff-+ (pow X p *ₚ block k) (-ₚ (X *ₚ block k)) i) (trans (cong (_+_ (coeff (pow X p *ₚ block k) i))
    (trans (coeff-neg (X *ₚ block k) i) (cong -_ (Monic.below low i
      (NP.≤-trans (s≤s (s≤s (NP.m≤n+m _ q))) h))))) (Z.+-identityʳ _))

basis : ℕ → Poly
basis j = pow X (j Nat.% p) *ₚ block (j Nat./ p)

triangular : ∀ j → Monic j (basis j)
triangular j = Monic-deg (sym (m≡m%n+[m/n]*n j p)) (Monic-Xpow (j Nat.% p) (monic (j Nat./ p)))

at-X : ∀ x → eval X x ≡ x
at-X x = trans (Z.+-identityˡ _) (trans (cong (x *_) (eval-const (+ 1) x)) (Z.*-identityʳ x))

at-pow : ∀ x k → eval (pow X k) x ≡ zpow x k
at-pow x zero = eval-const (+ 1) x
at-pow x (suc k) = trans (eval-* X (pow X k) x) (cong₂ _*_ (at-X x) (at-pow x k))

factor : ∀ a x b → a * b + (- (x * b)) ≡ (a - x) * b
factor = solve-∀

product : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
product = solve-∀

div : ∀ x k → zpow (+ p) k ∣ eval (block k) x
div x zero = divides (+ 1) (trans (eval-const (+ 1) x) refl)
div x (suc k) with fermat x | div x k
... | divides u e | divides v f = divides (u * v)
  (trans (eval-+ (pow X p *ₚ block k) (-ₚ (X *ₚ block k)) x)
  (trans (cong₂ _+_ (trans (eval-* (pow X p) (block k) x) (cong (λ a → a * eval (block k) x) (at-pow x p)))
    (trans (eval-neg (X *ₚ block k) x) (cong -_ (trans (eval-* X (block k) x) (cong (λ a → a * eval (block k) x) (at-X x))))))
  (trans (factor (zpow x p) x (eval (block k) x)) (trans (cong₂ _*_ e f) (product u (+ p) v (zpow (+ p) k))))))

open import Data.Integer.Divisibility.Signed using (∣n⇒∣m*n)
open import Relation.Binary.PropositionalEquality using (subst)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_; sum-cong-≋)
open import Matrix.Determinant R using (det; ∏)
open import Integer.ColumnBudget using (columns; change)
open import Arithmetic.VandermondeInverse R using (pw; eval-tabulate; tabulate-coeff)
open import Polynomial.ListRing R using (eval-cong)

module Evaluation {n} (x : Fin n → ℤ) where
  V U : Matrix n n
  V i j = pw (x i) (toℕ j)
  U i j = coeff (basis (toℕ j)) (toℕ i)

  unchanged : det V ≡ det (V · U)
  unchanged = change V U (λ i j → Monic.below (triangular (toℕ j)) (toℕ i))
    (λ i → Monic.top (triangular (toℕ i)))

  evaluate : ∀ i j → (V · U) i j ≡ eval (basis (toℕ j)) (x i)
  evaluate i j = trans (sum-cong-≋ (λ l → Z.*-comm (V i l) (U l j)))
    (trans (sym (eval-tabulate (λ l → U l j) (x i)))
      (eval-cong (x i) (tabulate-coeff n (basis (toℕ j))
        (λ k h → Monic.below (triangular (toℕ j)) k (NP.≤-trans (toℕ<n j) h)))))

  weight : Fin n → ℤ
  weight j = zpow (+ p) (toℕ j Nat./ p)

  entry : ∀ i j → weight j ∣ (V · U) i j
  entry i j = subst (weight j ∣_) (sym (trans (evaluate i j)
    (eval-* (pow X (toℕ j Nat.% p)) (block (toℕ j Nat./ p)) (x i))))
    (∣n⇒∣m*n (eval (pow X (toℕ j Nat.% p)) (x i)) (div (x i) (toℕ j Nat./ p)))

  budget : ∏ weight ∣ det V
  budget = subst (∏ weight ∣_) (sym unchanged) (columns (V · U) weight entry)
