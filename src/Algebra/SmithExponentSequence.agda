{-# OPTIONS --safe --without-K #-}
-- The local exponents of a full-rank Smith form as a nondecreasing sequence ℕ → ℕ.
--
-- Let s be a Smith form with n columns whose first n pivots are nonzero. `exps i` is v(dᵢ) for i < n,
-- and the total v(d₀) + … + v(d_{n−1}) for i ≥ n. It is nondecreasing (`exps-mono`), π^{exps i} ∣ dᵢ for every i
-- (`exps-divides`; the pivots past n are 0), and its sums are the exponent sums `vsum` (`vsum-exps`).
-- This is the sequence that `Algebra.SubmoduleLengthGeneral.stack-exponents-≥-general` takes as input.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SmithExponentSequence {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Algebra.SmithShape R using (Smith; no-rows; no-cols; zeros; pivot; _∥_; ∥-refl; ∥-trans; ∥-zero; ∥-cong)
open import Algebra.SmithDivisors R using (factor; product)
open import Algebra.SmithLocalExponents R using (vsum; factor-chain; exponent-cong)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; valuation-dvd; ≤⇒divides; Dvd; πpow)
open import Fin.ExponentSums using (Sx)

-- dₐ ∥ d_b for a ≤ b.
factor-chain-≤ : ∀ {m n} {A : Matrix m n} (s : Smith A) a b → a ≤ b → factor s a ∥ factor s b
factor-chain-≤ s a b le = P.subst (λ z → factor s a ∥ factor s z) (NP.m∸n+n≡m le) (go (b ℕ.∸ a))
  where
  go : ∀ i → factor s a ∥ factor s (i ℕ.+ a)
  go zero = ∥-refl
  go (suc i) = ∥-trans (go i) (factor-chain s (i ℕ.+ a))

-- There are at most n pivots in n columns.
factor-past : ∀ {m n} {A : Matrix m n} (s : Smith A) i → n ≤ i → factor s i ≈ 0#
factor-past (no-rows A) i le = refl
factor-past (no-cols A) i le = refl
factor-past (zeros A z) i le = refl
factor-past (pivot d B nz e dv s) (suc i) (s≤s le) = factor-past s i le

-- Every factor of a nonzero product is nonzero.
product-factor-nz : ∀ (g : ℕ → Carrier) n → ¬ (product g n ≈ 0#) → ∀ i → i < n → ¬ (g i ≈ 0#)
product-factor-nz g (suc n) nz zero lt e = nz (trans (*-congʳ e) (zeroˡ _))
product-factor-nz g (suc n) nz (suc i) (s≤s lt) =
  product-factor-nz (λ j → g (suc j)) n (λ e → nz (trans (*-congˡ e) (zeroʳ _))) i lt

module _ (U : Uniformizer) where

  -- One term is at most the sum.
  term-≤ : ∀ (g : ℕ → Carrier) n (nz : ∀ i → i < n → ¬ (g i ≈ 0#)) i (lt : i < n) →
    valuation U (g i) (nz i lt) ≤ vsum U g n nz
  term-≤ g (suc n) nz zero lt =
    NP.≤-trans (NP.≤-reflexive (exponent-cong U (nz 0 lt) (nz 0 (s≤s z≤n)) refl)) (NP.m≤m+n _ _)
  term-≤ g (suc n) nz (suc i) (s≤s lt) =
    NP.≤-trans (term-≤ (λ j → g (suc j)) n (λ j l → nz (suc j) (s≤s l)) i lt) (NP.m≤n+m _ _)

  -- A sequence that agrees with the valuations has the same sums.
  vsum-Sx : ∀ (g : ℕ → Carrier) (e : ℕ → ℕ) n (nz : ∀ i → i < n → ¬ (g i ≈ 0#)) →
    (∀ i lt → valuation U (g i) (nz i lt) P.≡ e i) → vsum U g n nz P.≡ Sx e n
  vsum-Sx g e zero nz h = P.refl
  vsum-Sx g e (suc n) nz h = P.cong₂ ℕ._+_ (h 0 (s≤s z≤n))
    (vsum-Sx (λ i → g (suc i)) (λ i → e (suc i)) n (λ i l → nz (suc i) (s≤s l)) (λ i l → h (suc i) (s≤s l)))

  module _ {m n} {A : Matrix m n} (s : Smith A) (nz : ∀ i → i < n → ¬ (factor s i ≈ 0#)) where

    private
      total = vsum U (factor s) n nz

      pick : ∀ i → Dec (i < n) → ℕ
      pick i (yes lt) = valuation U (factor s i) (nz i lt)
      pick i (no _) = total

      pick-mono : ∀ a b p q → a ≤ b → pick a p ≤ pick b q
      pick-mono a b (yes p) (yes q) le = valuation-dvd U _ _ (nz a p) (nz b q) (factor-chain-≤ s a b le)
      pick-mono a b (yes p) (no _) le = term-≤ (factor s) n nz a p
      pick-mono a b (no ¬p) (yes q) le = ⊥-elim (¬p (NP.≤-<-trans le q))
      pick-mono a b (no _) (no _) le = NP.≤-refl

      pick-divides : ∀ i p → Dvd (πpow U (pick i p)) (factor s i)
      pick-divides i (yes p) = ≤⇒divides U _ (nz i p) _ NP.≤-refl
      pick-divides i (no ¬p) = ∥-cong (sym (factor-past s i (NP.≮⇒≥ ¬p))) ∥-zero

      pick-val : ∀ i lt p → valuation U (factor s i) (nz i lt) P.≡ pick i p
      pick-val i lt (yes p) = exponent-cong U (nz i lt) (nz i p) refl
      pick-val i lt (no ¬p) = ⊥-elim (¬p lt)

    exps : ℕ → ℕ
    exps i = pick i (i NP.<? n)

    exps-mono : ∀ a b → a ≤ b → exps a ≤ exps b
    exps-mono a b = pick-mono a b (a NP.<? n) (b NP.<? n)

    exps-divides : ∀ i → Dvd (πpow U (exps i)) (factor s i)
    exps-divides i = pick-divides i (i NP.<? n)

    exps-val : ∀ i lt → valuation U (factor s i) (nz i lt) P.≡ exps i
    exps-val i lt = pick-val i lt (i NP.<? n)

    vsum-exps : ∀ j (le : j ≤ n) (nz′ : ∀ i → i < j → ¬ (factor s i ≈ 0#)) → vsum U (factor s) j nz′ P.≡ Sx exps j
    vsum-exps j le nz′ = vsum-Sx (factor s) exps j nz′ λ i lt →
      P.trans (exponent-cong U (nz′ i lt) (nz i (NP.<-≤-trans lt le)) refl) (exps-val i (NP.<-≤-trans lt le))
