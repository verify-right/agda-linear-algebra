{-# OPTIONS --safe --without-K #-}
-- lcm(1,…,n+1) ≥ 2^n (Nair 1982), from the factorial divisibility of `Arithmetic.LcmFactorial`.
--
-- Binomial coefficients are Pascal's triangle `pas a b` (= C(a+b, a)), so no subtraction occurs.
--   * `pas-factorial`: pas a b · (a! b!) = (a+b)!.
--   * `nair-pas`: (a+b+1) · pas a b divides L(a+b+1)  (cancel a! b! in `beta-divides`).
--   * `row-sum`: the sum of pas i (n−i) over i ≤ n is 2^n.
--   * Each of the n+1 terms of the row, times (n+1), is at most L(n+1). Summing gives
--     (n+1)·2^n ≤ (n+1)·L(n+1), so `2^n ≤ L(n+1)`. No unimodality of binomial coefficients is needed.
-- Source: M. Nair, "On Chebyshev-type inequalities for primes", Amer. Math. Monthly 89 (1982) 126–129.
module Arithmetic.LcmLowerBound where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _!; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; *-cancelˡ-∣; ∣⇒≤; ∣-trans; divides)
open import Data.Nat.Properties using (_!*_!≢0)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver
open import Arithmetic.LcmFactorial using (L; beta-divides; L-nonzero)

pas : ℕ → ℕ → ℕ
pas zero b = 1
pas (suc a) zero = 1
pas (suc a) (suc b) = pas a (suc b) + pas (suc a) b

pas-zeroʳ : ∀ a → pas a 0 ≡ 1
pas-zeroʳ zero = refl
pas-zeroʳ (suc a) = refl

pas-factorial : ∀ a b → pas a b * (a ! * b !) ≡ (a + b) !
pas-factorial zero b = P.trans (P.cong (_+ 0) (NP.+-identityʳ (b !))) (NP.+-identityʳ (b !))
pas-factorial (suc a) zero = P.trans (P.cong (λ x → 1 * (suc a ! * x)) refl)
  (P.trans (NP.+-identityʳ _) (P.trans (NP.*-identityʳ _) (P.cong _! (P.sym (NP.+-identityʳ (suc a))))))
pas-factorial (suc a) (suc b) = P.trans split (P.trans (P.cong₂ _+_ (P.cong (suc a *_) e1) (P.cong (suc b *_) e2)) (P.trans close (P.cong _! (P.cong suc (P.sym (NP.+-suc a b))))))
  where
  p = pas a (suc b)
  q = pas (suc a) b
  F = (suc (a + b)) !
  e1 : p * (a ! * (suc b * b !)) ≡ F
  e1 = P.trans (pas-factorial a (suc b)) (P.cong _! (NP.+-suc a b))
  e2 : q * (suc a * a ! * b !) ≡ F
  e2 = pas-factorial (suc a) b
  split : (p + q) * (suc a * a ! * (suc b * b !)) ≡ suc a * (p * (a ! * (suc b * b !))) + suc b * (q * (suc a * a ! * b !))
  split = solve 6 (λ p q a! b! a b → (p :+ q) :* ((con 1 :+ a) :* a! :* ((con 1 :+ b) :* b!))
            := (con 1 :+ a) :* (p :* (a! :* ((con 1 :+ b) :* b!))) :+ (con 1 :+ b) :* (q :* ((con 1 :+ a) :* a! :* b!))) refl p q (a !) (b !) a b
  close : suc a * F + suc b * F ≡ suc (suc (a + b)) * F
  close = solve 3 (λ a b F → (con 1 :+ a) :* F :+ (con 1 :+ b) :* F := (con 2 :+ (a :+ b)) :* F) refl a b F

nair-pas : ∀ a b → suc (a + b) * pas a b ∣ L (suc (a + b))
nair-pas a b = *-cancelʳ-∣ (a ! * b !) {{a !* b !≢0}} (P.subst₂ _∣_ lhs rhs (beta-divides a b))
  where
  open import Data.Nat.Divisibility using (*-cancelʳ-∣)
  lhs : (suc (a + b)) ! ≡ suc (a + b) * pas a b * (a ! * b !)
  lhs = P.trans (P.cong (suc (a + b) *_) (P.sym (pas-factorial a b))) (P.sym (NP.*-assoc (suc (a + b)) (pas a b) (a ! * b !)))
  rhs : a ! * b ! * L (suc (a + b)) ≡ L (suc (a + b)) * (a ! * b !)
  rhs = NP.*-comm (a ! * b !) (L (suc (a + b)))

------------------------------------------------------------------------
-- Row sums. S a b = Σ_{i ≤ a} pas i (a + b − i).

S : ℕ → ℕ → ℕ
S zero b = 1
S (suc a) b = S a (suc b) + pas (suc a) b

S-pascal : ∀ a b → S (suc a) (suc b) ≡ S (suc a) b + S a (suc b)
S-pascal zero b = solve 1 (λ x → con 1 :+ (con 1 :+ x) := (con 1 :+ x) :+ con 1) refl (pas 1 b)
S-pascal (suc a) b = P.trans (P.cong (_+ pas (suc (suc a)) (suc b)) (S-pascal a (suc b))) (P.trans
  (solve 4 (λ X Y Z W → (X :+ Y) :+ (Z :+ W) := X :+ ((Y :+ Z) :+ W)) refl X Y Z W)
  (solve 2 (λ X W → X :+ (X :+ W) := (X :+ W) :+ X) refl X W))
  where
  X = S (suc a) (suc b)
  Y = S a (suc (suc b))
  Z = pas (suc a) (suc b)
  W = pas (suc (suc a)) b

-- The row of length n+2 sums to twice the row of length n+1.
S-double : ∀ n → S (suc n) 0 ≡ S n 0 + S n 0
S-double zero = refl
S-double (suc m) = P.trans (P.cong (_+ 1) (S-pascal m 0)) (NP.+-assoc (S (suc m) 0) (S m 1) 1)

row-sum : ∀ n → S n 0 ≡ 2 ^ n
row-sum zero = refl
row-sum (suc n) = P.trans (S-double n) (P.trans (P.cong₂ _+_ ih ih) (solve 1 (λ x → x :+ x := con 2 :* x) refl (2 ^ n)))
  where ih = row-sum n

bound : ∀ a b c Lm → (∀ i j → i + j ≡ a + b → c * pas i j ≤ Lm) → c * S a b ≤ suc a * Lm
bound zero b c Lm h = P.subst (c * 1 ≤_) (P.sym (NP.+-identityʳ Lm)) (h 0 b refl)
bound (suc a) b c Lm h = NP.≤-trans (NP.≤-reflexive (NP.*-distribˡ-+ c (S a (suc b)) (pas (suc a) b)))
  (NP.≤-trans (NP.+-mono-≤ ih (h (suc a) b refl)) (NP.≤-reflexive (NP.+-comm (suc a * Lm) Lm)))
  where
  ih : c * S a (suc b) ≤ suc a * Lm
  ih = bound a (suc b) c Lm (λ i j e → h i j (P.trans e (NP.+-suc a b)))

lcm-lower-bound : ∀ n → 2 ^ n ≤ L (suc n)
lcm-lower-bound n = NP.*-cancelˡ-≤ (suc n) {{_}} (P.subst (λ x → suc n * x ≤ suc n * L (suc n)) (row-sum n) (bound n 0 (suc n) (L (suc n)) h))
  where
  h : ∀ i j → i + j ≡ n + 0 → suc n * pas i j ≤ L (suc n)
  h i j e = ∣⇒≤ {{L-nonzero (suc n)}} (P.subst (λ x → suc x * pas i j ∣ L (suc x)) (P.trans e (NP.+-identityʳ n)) (nair-pas i j))
