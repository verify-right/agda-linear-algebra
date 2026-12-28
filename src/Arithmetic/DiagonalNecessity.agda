{-# OPTIONS --safe --without-K #-}
-- Necessity of cumulative domination for restriction of integer diagonal matrices.
--
-- Let p ≥ 2, T = diag(p^aᵢ) (m × m) and Q = diag(p^bⱼ) (n × n). If T = L Q R over ℤ, then for every
-- precision k, #{i | aᵢ < k} ≤ #{j | bⱼ < k}.
-- Proof (no structure theory of modules over ℤ/p^k). Let I = {i | aᵢ < k}, J = {j | bⱼ < k},
-- s = |I|, t = |J|, and suppose t < s. The t × s matrix B = R|_{J×I} has a primitive kernel vector x
-- (`Arithmetic.PrimitiveKernel`). Row i ∈ I of T = L Q R gives
--     p^aᵢ xᵢ = Σ_{i'∈I} Tᵢᵢ' xᵢ' = Σⱼ Lᵢⱼ p^bⱼ (Σ_{i'∈I} Rⱼᵢ' xᵢ').
-- For j ∈ J the inner sum is (B x)_j = 0; for j ∉ J, p^k ∣ p^bⱼ. So p^k ∣ p^aᵢ xᵢ with aᵢ < k, hence
-- p ∣ xᵢ for every i ∈ I. Then p divides all coordinates of the primitive vector x, so p ∣ 1.
-- This is the standard Smith-form count behind the diagonal-profile order; it needs only the
-- primitive kernel lemma, and gives the inequality used in the integer diagonal restriction criterion.
module Arithmetic.DiagonalNecessity where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as NDiv
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
import Data.Bool.Base
import Data.Unit.Base
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed as ZD using (_∣_; divides; ∣-trans; ∣ᵤ⇒∣; *-cancelˡ-∣)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
import Algebra.FinSumSupport ZP.+-0-monoid as Support
open import Integer.Smith using (∣-sum)
open import Data.Integer.Divisibility.Signed using (∣n⇒∣m*n; ∣m⇒∣m*n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Finite.Enum
open import Arithmetic.PrimitiveKernel

-- A sum with one possibly nonzero term.
sum-single : ∀ {n} (v : Fin n) (f : Fin n → ℤ) → (∀ w → w ≢ v → f w ≡ + 0) → sum f ≡ f v
sum-single v f = Support.sum-single f v

------------------------------------------------------------------------
-- The theorem

pw : ℕ → ℕ → ℤ
pw p e = + (p ^ e)

-- Entries of L · diag(p^b) · R.
T : ∀ {m n} → ℕ → (Fin n → ℕ) → Matrix m n → Matrix n m → Fin m → Fin m → ℤ
T p b L R i i′ = sum (λ j → L i j ℤ.* (pw p (b j) ℤ.* R j i′))

private
  <ᵇ⇒< : ∀ {a k} → (a ℕ.<ᵇ k) ≡ true → a < k
  <ᵇ⇒< {a} {k} e = NP.<ᵇ⇒< a k (subst Data.Bool.Base.T (sym e) Data.Unit.Base.tt)
  <⇒<ᵇ-false : ∀ {a k} → (a ℕ.<ᵇ k) ≡ false → k ≤ a
  <⇒<ᵇ-false {a} {k} e = NP.≮⇒≥ (λ lt → subst Data.Bool.Base.T e (NP.<⇒<ᵇ lt))

module _ (p′ : ℕ) {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) (L : Matrix m n) (R : Matrix n m)
         (diag : ∀ i → T (suc (suc p′)) b L R i i ≡ pw (suc (suc p′)) (a i))
         (offd : ∀ i i′ → i ≢ i′ → T (suc (suc p′)) b L R i i′ ≡ + 0) where
  private
    p : ℕ
    p = suc (suc p′)
    P : ℕ → ℤ
    P = pw p

  -- p^e is nonzero.
  pw-nz : ∀ e → ℤ.NonZero (P e)
  pw-nz e = NP.m^n≢0 p e

  -- p^(k) ∣ p^(b) if k ≤ b.
  pw-∣ : ∀ {k c} → k ≤ c → P k ∣ P c
  pw-∣ {k} {c} le = ∣ᵤ⇒∣ (NDiv.n≤o⇒m^n∣m^o p le)

  -- From p^k ∣ p^a x with a < k, p ∣ x.
  peel : ∀ {a k x} → a < k → P k ∣ P a ℤ.* x → + p ∣ x
  peel {a} {k} {x} lt d with NP.m≤n⇒∃[o]m+o≡n lt
  ... | o , refl = ∣-trans {+ p} {+ p ℤ.* P o} {x} (divides (P o) (ZP.*-comm (+ p) (P o))) c
    where
    swap : ∀ x y z → (x ℤ.* y) ℤ.* z ≡ y ℤ.* (x ℤ.* z)
    swap = solve-∀
    pk : P (suc a ℕ.+ o) ≡ P a ℤ.* (+ p ℤ.* P o)
    pk = trans (cong +_ (NP.^-distribˡ-+-* p (suc a) o))
           (trans (ZP.pos-* (p ℕ.* p ^ a) (p ^ o))
             (trans (cong (ℤ._* P o) (ZP.pos-* p (p ^ a))) (swap (+ p) (P a) (P o))))
    d′ : P a ℤ.* (+ p ℤ.* P o) ∣ P a ℤ.* x
    d′ = subst (_∣ P a ℤ.* x) pk d
    c : + p ℤ.* P o ∣ x
    c = *-cancelˡ-∣ (P a) {{pw-nz a}} d′

  -- p does not divide 1.
  p∤1 : + p ∣ + 1 → Data.Empty.⊥
  p∤1 d with NDiv.∣1⇒≡1 (ZD.∣⇒∣ᵤ d)
  ... | ()

  SA : ℕ → Fin m → Bool
  SA k i = a i ℕ.<ᵇ k
  SB : ℕ → Fin n → Bool
  SB k j = b j ℕ.<ᵇ k

  -- The row identity: p^aᵢ x = Σⱼ Lᵢⱼ p^bⱼ (Σ_{v'} Rⱼ,elt v' x v') for i = elt v.
  module Row (k : ℕ) (EA : Enumeration (SA k)) (x : Fin (Enumeration.n EA) → ℤ) where
    open Enumeration EA renaming (n to s; elt to eA)
    y : Fin n → ℤ
    y j = sum (λ v′ → R j (eA v′) ℤ.* x v′)

    reassoc : ∀ l q r x → (l ℤ.* (q ℤ.* r)) ℤ.* x ≡ l ℤ.* (q ℤ.* (r ℤ.* x))
    reassoc = solve-∀

    row : ∀ v → P (a (eA v)) ℤ.* x v ≡ sum (λ j → L (eA v) j ℤ.* (P (b j) ℤ.* y j))
    row v = trans (sym (cong (ℤ._* x v) (diag (eA v)))) (trans (sym (sum-single v (λ v′ → T p b L R (eA v) (eA v′) ℤ.* x v′) off)) swapped)
      where
      off : ∀ w → w ≢ v → T p b L R (eA v) (eA w) ℤ.* x w ≡ + 0
      off w ne = trans (cong (ℤ._* x w) (offd (eA v) (eA w) (λ e → ne (inj (sym e))))) (ZP.*-zeroˡ (x w))
      swapped : sum (λ v′ → T p b L R (eA v) (eA v′) ℤ.* x v′) ≡ sum (λ j → L (eA v) j ℤ.* (P (b j) ℤ.* y j))
      swapped =
        trans (sum-cong-≋ {s} (λ v′ → *-distribʳ-sum {n} (x v′) (λ j → L (eA v) j ℤ.* (P (b j) ℤ.* R j (eA v′)))))
          (trans (∑-comm {s} {n} (λ v′ j → (L (eA v) j ℤ.* (P (b j) ℤ.* R j (eA v′))) ℤ.* x v′))
            (sum-cong-≋ {n} (λ j →
              trans (sum-cong-≋ {s} (λ v′ → reassoc (L (eA v) j) (P (b j)) (R j (eA v′)) (x v′)))
                (trans (sym (*-distribˡ-sum {s} (L (eA v) j) (λ v′ → P (b j) ℤ.* (R j (eA v′) ℤ.* x v′))))
                  (cong (λ z → L (eA v) j ℤ.* z) (sym (*-distribˡ-sum {s} (P (b j)) (λ v′ → R j (eA v′) ℤ.* x v′))))))))

  -- Cumulative domination: #{i | aᵢ < k} ≤ #{j | bⱼ < k}.
  necessity : ∀ k → Enumeration.n (enum (SA k)) ≤ Enumeration.n (enum (SB k))
  necessity k with Enumeration.n EA NP.≤? Enumeration.n EB
    where EA = enum (SA k); EB = enum (SB k)
  ... | yes le = le
  ... | no ¬le = ⊥-elim (contra (NP.≰⇒> ¬le))
    where
    EA = enum (SA k)
    EB = enum (SB k)
    open Enumeration EA renaming (n to s; elt to eA; in-S to inA)
    open Enumeration EB renaming (n to t; elt to eB; index to indexB)
    B : Matrix t s
    B u v = R (eB u) (eA v)
    contra : t < s → Data.Empty.⊥
    contra lt = p∤1 (Primitive.common-divisor Pk (+ p) allDiv)
      where
      Pk = primitive-kernel B lt
      x = Primitive.vector Pk
      open Row k EA x
      yzero : ∀ j → SB k j ≡ true → y j ≡ + 0
      yzero j h with indexB j h
      ... | u , e = subst (λ z → y z ≡ + 0) e (Primitive.kernel Pk u)
      term : ∀ i j → P k ∣ L i j ℤ.* (P (b j) ℤ.* y j)
      term i j with SB k j in eq
      ... | true = subst (P k ∣_) (sym (trans (cong (λ z → L i j ℤ.* (P (b j) ℤ.* z)) (yzero j eq))
                        (trans (cong (L i j ℤ.*_) (ZP.*-zeroʳ (P (b j)))) (ZP.*-zeroʳ (L i j))))) (divides (+ 0) refl)
      ... | false = ∣n⇒∣m*n (L i j) (∣m⇒∣m*n (y j) (pw-∣ {k} {b j} (<⇒<ᵇ-false {b j} {k} eq)))
      total : ∀ v → P k ∣ P (a (eA v)) ℤ.* x v
      total v = subst (P k ∣_) (sym (row v)) (∣-sum (P k) _ (term (eA v)))
      allDiv : ∀ v → + p ∣ x v
      allDiv v = peel {a (eA v)} {k} {x v} (<ᵇ⇒< {a (eA v)} {k} (inA v)) (total v)
