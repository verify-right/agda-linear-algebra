{-# OPTIONS --safe --without-K #-}
-- Pull-back of divisors along a finite map of points with ramification indices, and the degree formula.
--
-- Data: points X and Y with decidable equality, φ : X → Y with every fibre listed without repetition
-- (`FiniteMap`), ramification indices e : X → ℕ.  φ*D = Σ_P e(P)·D(φ P)·P.
--
-- Results.
--   `coeff-pullback`   coeff (φ*D) P = e(P) · coeff D (φ P); so φ* respects ≈, is additive, commutes with negation
--                      and is monotone.
--   `degree-pullback`  if Σ_{φ P = Q} e(P)·f(P) = n for every Q, then for every weight w on Y
--                      Σ_P (φ*D)(P)·f(P)·w(φ P) = n · Σ_Q D(Q)·w(Q).
--   `degree-pullback-residue`  the case w = 1: the degree of φ*D with weights f is n · degree D.
--
-- f(P) is the residue degree [k(P) : k(φ P)].  The hypothesis Σ e·f = n (the fundamental identity of an extension of
-- degree n) is an argument; it is not derived from a field extension here.
--
-- References: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Definition 3.1.8, Theorem 3.1.11
-- and Corollary 3.1.14.  Lean counterparts: TauCeti `degree_divisorPullback` (Riemann surfaces, f = 1),
-- https://github.com/TauCetiProject/TauCeti/blob/27ba1c4f01c/TauCeti/Analysis/Complex/RiemannSurface/Divisor/Basic.lean#L143 ;
-- Mathlib `Ideal.sum_ramification_inertia` (the hypothesis, for Dedekind domains),
-- https://github.com/leanprover-community/mathlib4/blob/35ec9f9683/Mathlib/NumberTheory/RamificationInertia/Basic.lean#L610 .
open import Relation.Binary.Definitions using (DecidableEquality)

module Algebra.DivisorPullback {a b} {X : Set a} {Y : Set b}
  (_≟ˣ_ : DecidableEquality X) (_≟ʸ_ : DecidableEquality Y) where

open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; -_; _+_; _*_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Nat.ListAction using (sum)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base as ℕ using (ℕ)
import Level
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality
open import Algebra.Divisor _≟ˣ_ as Dˣ using () renaming (Divisor to Divisorˣ)
open import Algebra.Divisor _≟ʸ_ as Dʸ using () renaming (Divisor to Divisorʸ)

record FiniteMap : Set (a Level.⊔ b) where
  field
    φ        : X → Y
    fibre    : Y → List X
    over     : ∀ Q → All (λ P → φ P ≡ Q) (fibre Q)
    complete : ∀ P → P ∈ fibre (φ P)
    unique   : ∀ Q → Unique (fibre Q)

module Pullback (M : FiniteMap) (e : X → ℕ) where
  open FiniteMap M

  lift : Y → ℤ → Divisorˣ
  lift Q n = map (λ P → P , + e P * n) (fibre Q)

  pullback : Divisorʸ → Divisorˣ
  pullback [] = []
  pullback ((Q , n) ∷ D) = lift Q n ++ pullback D

  private
    absent : ∀ (g : X → ℤ) P xs → P ∉ xs → Dˣ.coeff (map (λ x → x , g x) xs) P ≡ 0ℤ
    absent g P [] _ = refl
    absent g P (x ∷ xs) out = cong₂ _+_ (Dˣ.at-other (g x) (out ∘ here)) (absent g P xs (out ∘ there))

    present : ∀ (g : X → ℤ) P xs → Unique xs → P ∈ xs → Dˣ.coeff (map (λ x → x , g x) xs) P ≡ g P
    present g P (x ∷ xs) (x≢ ∷ u) (here refl) = trans
      (cong₂ _+_ (Dˣ.at-same P (g P)) (absent g P xs (λ i → All.lookup x≢ i refl)))
      (ℤP.+-identityʳ (g P))
    present g P (x ∷ xs) (x≢ ∷ u) (there i) = trans
      (cong₂ _+_ (Dˣ.at-other (g x) (All.lookup x≢ i ∘ sym)) (present g P xs u i))
      (ℤP.+-identityˡ (g P))

    coeff-lift : ∀ Q n P → Dˣ.coeff (lift Q n) P ≡ + e P * Dʸ.at Q n (φ P)
    coeff-lift Q n P with φ P ≟ʸ Q
    ... | yes refl = present (λ x → + e x * n) P (fibre (φ P)) (unique (φ P)) (complete P)
    ... | no φP≢Q = trans (absent (λ x → + e x * n) P (fibre Q) (λ i → φP≢Q (All.lookup (over Q) i)))
                          (sym (ℤP.*-zeroʳ (+ e P)))

  coeff-pullback : ∀ D P → Dˣ.coeff (pullback D) P ≡ + e P * Dʸ.coeff D (φ P)
  coeff-pullback [] P = sym (ℤP.*-zeroʳ (+ e P))
  coeff-pullback ((Q , n) ∷ D) P = trans (Dˣ.coeff-++ (lift Q n) (pullback D) P)
    (trans (cong₂ _+_ (coeff-lift Q n P) (coeff-pullback D P))
      (sym (ℤP.*-distribˡ-+ (+ e P) (Dʸ.at Q n (φ P)) (Dʸ.coeff D (φ P)))))

  pullback-cong : ∀ {D E} → D Dʸ.≈ E → pullback D Dˣ.≈ pullback E
  pullback-cong {D} {E} h P =
    trans (coeff-pullback D P) (trans (cong (+ e P *_) (h (φ P))) (sym (coeff-pullback E P)))

  pullback-++ : ∀ D E → pullback (D ++ E) Dˣ.≈ pullback D ++ pullback E
  pullback-++ D E P = trans (coeff-pullback (D ++ E) P) (trans (cong (+ e P *_) (Dʸ.coeff-++ D E (φ P)))
    (trans (ℤP.*-distribˡ-+ (+ e P) (Dʸ.coeff D (φ P)) _)
      (sym (trans (Dˣ.coeff-++ (pullback D) (pullback E) P)
                  (cong₂ _+_ (coeff-pullback D P) (coeff-pullback E P))))))

  pullback-negate : ∀ D → pullback (Dʸ.negate D) Dˣ.≈ Dˣ.negate (pullback D)
  pullback-negate D P = trans (coeff-pullback (Dʸ.negate D) P) (trans (cong (+ e P *_) (Dʸ.coeff-negate D (φ P)))
    (trans (sym (ℤP.neg-distribʳ-* (+ e P) _))
      (sym (trans (Dˣ.coeff-negate (pullback D) P) (cong -_ (coeff-pullback D P))))))

  pullback-mono : ∀ {D E} → D Dʸ.≤ᴰ E → pullback D Dˣ.≤ᴰ pullback E
  pullback-mono {D} {E} h P = subst₂ ℤ._≤_ (sym (coeff-pullback D P)) (sym (coeff-pullback E P))
    (ℤP.*-monoˡ-≤-nonNeg (+ e P) (h (φ P)))

  module Degree (f : X → ℕ) (n : ℕ)
    (fundamental : ∀ Q → sum (map (λ P → e P ℕ.* f P) (fibre Q)) ≡ n) where

    private
      terms : ∀ (w : Y → ℤ) Q m xs → All (λ P → φ P ≡ Q) xs →
        Dˣ.pair (λ P → + f P * w (φ P)) (map (λ P → P , + e P * m) xs)
          ≡ + sum (map (λ P → e P ℕ.* f P) xs) * (m * w Q)
      terms w Q m [] [] = sym (ℤP.*-zeroˡ (m * w Q))
      terms w Q m (x ∷ xs) (p ∷ ps) = trans
        (cong₂ _+_ (cong (λ y → + e x * m * (+ f x * w y)) p) (terms w Q m xs ps))
        (trans (solve 5 (λ e m f v s → e :* m :* (f :* v) :+ s :* (m :* v) := (e :* f :+ s) :* (m :* v)) refl
                  (+ e x) m (+ f x) (w Q) (+ sum (map (λ P → e P ℕ.* f P) xs)))
          (cong (λ c → (c + + sum (map (λ P → e P ℕ.* f P) xs)) * (m * w Q)) (sym (ℤP.pos-* (e x) (f x)))))
        where open +-*-Solver

    degree-pullback : ∀ (w : Y → ℤ) D →
      Dˣ.pair (λ P → + f P * w (φ P)) (pullback D) ≡ + n * Dʸ.pair w D
    degree-pullback w [] = sym (ℤP.*-zeroʳ (+ n))
    degree-pullback w ((Q , m) ∷ D) = trans (Dˣ.pair-++ _ (lift Q m) (pullback D))
      (trans (cong₂ _+_
               (trans (terms w Q m (fibre Q) (over Q)) (cong (λ k → + k * (m * w Q)) (fundamental Q)))
               (degree-pullback w D))
             (sym (ℤP.*-distribˡ-+ (+ n) (m * w Q) (Dʸ.pair w D))))

    degree-pullback-residue : ∀ D → Dˣ.pair (λ P → + f P) (pullback D) ≡ + n * Dʸ.degree D
    degree-pullback-residue D = trans
      (Dˣ.pair-weight (λ P → sym (ℤP.*-identityʳ (+ f P))) (pullback D))
      (degree-pullback (λ _ → 1ℤ) D)
