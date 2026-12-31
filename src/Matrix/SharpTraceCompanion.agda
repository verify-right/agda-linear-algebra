{-# OPTIONS --safe --without-K #-}
-- The power sequence of the companion matrix of XⁿP(1/X).
--
-- Let P(T) = c₀ + c₁T + … + cₙTⁿ, n = m + 1, and let C be the companion matrix (`Matrix.Companion`) of
-- XⁿP(1/X) = c₀Xⁿ + c₁X^{n−1} + … + cₙ, monic when c₀ = 1, that is with gⱼ = c_{n−j}.
--   `horner`: (Cⁱ·H k j)_{ab} = (C^{i+k})_{ab} + Σ_{t<k} g_{j+t}(C^{i+t})_{ab} for the Horner tails H of `Matrix.Companion`;
--   `companion-recurrence`: every entry sequence wₜ = (Cᵗ)_{ab} satisfies (P ⊛ w)_N = Σ_{t≤n} cₜ w_{N−t} = 0 for N ≥ n;
--   `trace-companion`: tr C = −c₁.
-- The first two restate `Matrix.Companion.companion-annihilates`, f(C) = 0, as a linear recurrence.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Matrix.SharpTraceCompanion (K : DiscreteOrderedField) (m : ℕ)
  (c : ℕ → DiscreteOrderedField.Carrier K) (c0 : c 0 ≡ DiscreteOrderedField.1# K) where

import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; inject₁; toℕ; fromℕ) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ-fromℕ)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing)
  using (sum; sum-cong-≋; sum-zero; I; _·_; delta-right; ·-identityʳ; ·-assoc; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid commutativeRing) using (∑-distrib-+)
open import Matrix.Trace (CommutativeRing.commutativeSemiring commutativeRing) using (tr)
open import Matrix.OrderedSignedLDL K using (I-sym)
open import Matrix.TraceSquareBound K using (power)
open import Polynomial.BoundedSum commutativeRing using (sumN; sumN-head; sumN-cong)
open import Polynomial.PowerSumRecursion commutativeRing using (Series; _⊛_)
open import Polynomial.LogDerivative commutativeRing using (series)

-- gⱼ = c_{n−j}.
g : ℕ → Carrier
g j = c (suc m ℕ.∸ j)

open import Matrix.Companion commutativeRing m g using (n; last; ng; C; H; companion-annihilates)

private
  right-scale : ∀ (X Y : Fin n → Fin n → Carrier) x a b →
    sum {n} (λ l → X a l * (x * I l b + Y l b)) ≡ x * X a b + (X · Y) a b
  right-scale X Y x a b = trans (sum-cong-≋ {n} (λ l → distribˡ (X a l) (x * I l b) (Y l b)))
    (trans (∑-distrib-+ {n} (λ l → X a l * (x * I l b)) (λ l → X a l * Y l b))
      (cong (_+ (X · Y) a b) (trans (sum-cong-≋ {n} (λ l → solve 3 (λ p x d → p :* (x :* d) := x :* (p :* d)) refl (X a l) x (I l b)))
        (trans (sym (*-distribˡ-sum {n} x (λ l → X a l * I l b))) (cong (x *_) (delta-right b (λ l → X a l)))))))

  pw : ℕ → Fin n → Fin n → Carrier
  pw = power C

horner : ∀ k j i a b → (pw i · H k j) a b ≡ pw (i ℕ.+ k) a b + sumN k (λ t → g (j ℕ.+ t) * pw (i ℕ.+ t) a b)
horner zero j i a b = trans (·-identityʳ (pw i) a b)
  (sym (trans (+-identityʳ _) (cong (λ k → pw k a b) (NP.+-identityʳ i))))
horner (suc k) j i a b = begin
  (pw i · H (suc k) j) a b
    ≡⟨ right-scale (pw i) (C · H k (suc j)) (g j) a b ⟩
  g j * pw i a b + (pw i · (C · H k (suc j))) a b
    ≡⟨ cong (g j * pw i a b +_) (sym (·-assoc (pw i) C (H k (suc j)) a b)) ⟩
  g j * pw i a b + (pw (suc i) · H k (suc j)) a b
    ≡⟨ cong (g j * pw i a b +_) (horner k (suc j) (suc i) a b) ⟩
  g j * pw i a b + (pw (suc i ℕ.+ k) a b + S)
    ≡⟨ solve 3 (λ x y s → x :+ (y :+ s) := y :+ (x :+ s)) refl (g j * pw i a b) (pw (suc i ℕ.+ k) a b) S ⟩
  pw (suc i ℕ.+ k) a b + (g j * pw i a b + S)
    ≡⟨ cong₂ (λ u v → pw u a b + (v + S)) (sym (NP.+-suc i k))
         (sym (cong₂ (λ u v → g u * pw v a b) (NP.+-identityʳ j) (NP.+-identityʳ i))) ⟩
  pw (i ℕ.+ suc k) a b + (g (j ℕ.+ 0) * pw (i ℕ.+ 0) a b + S)
    ≡⟨ cong (pw (i ℕ.+ suc k) a b +_) (cong (g (j ℕ.+ 0) * pw (i ℕ.+ 0) a b +_)
         (sumN-cong k (λ t _ → sym (cong₂ (λ u v → g u * pw v a b) (NP.+-suc j t) (NP.+-suc i t))))) ⟩
  pw (i ℕ.+ suc k) a b + (g (j ℕ.+ 0) * pw (i ℕ.+ 0) a b + sumN k (λ t → g (j ℕ.+ suc t) * pw (i ℕ.+ suc t) a b))
    ≡⟨ cong (pw (i ℕ.+ suc k) a b +_) (sym (sumN-head k (λ t → g (j ℕ.+ t) * pw (i ℕ.+ t) a b))) ⟩
  pw (i ℕ.+ suc k) a b + sumN (suc k) (λ t → g (j ℕ.+ t) * pw (i ℕ.+ t) a b) ∎
  where
  open ≡-Reasoning
  S = sumN k (λ t → g (suc j ℕ.+ t) * pw (suc i ℕ.+ t) a b)

private
  annihilate : ∀ i a b → pw (i ℕ.+ n) a b + sumN n (λ t → g t * pw (i ℕ.+ t) a b) ≡ 0#
  annihilate i a b = trans (sym (horner n 0 i a b))
    (trans (sum-cong-≋ {n} (λ l → trans (cong (pw i a l *_) (companion-annihilates l b)) (zeroʳ _))) (sum-zero n))

  ⊛-series : ∀ L (f s : Series) N → L ℕ.≤ N → (series (suc L) f ⊛ s) N ≡ sumN (suc L) (λ t → f t * s (N ℕ.∸ t))
  ⊛-series zero f s zero _ = trans (+-identityʳ _) (sym (+-identityˡ _))
  ⊛-series zero f s (suc N) _ = trans (+-identityʳ _) (sym (+-identityˡ _))
  ⊛-series (suc L) f s (suc N) (ℕ.s≤s le) =
    trans (cong (f 0 * s (suc N) +_) (⊛-series L (λ t → f (suc t)) s N le))
      (sym (sumN-head (suc L) (λ t → f t * s (suc N ℕ.∸ t))))

  sumN-rev : ∀ L f → sumN (suc L) f ≡ sumN (suc L) (λ t → f (L ℕ.∸ t))
  sumN-rev zero f = refl
  sumN-rev (suc L) f = trans (cong (_+ f (suc L)) (sumN-rev L f))
    (trans (+-comm _ _) (sym (sumN-head (suc L) (λ t → f (suc L ℕ.∸ t)))))

  index : ∀ i t → t ℕ.≤ n → i ℕ.+ n ℕ.∸ (n ℕ.∸ t) ≡ i ℕ.+ t
  index i t t≤n = begin
    i ℕ.+ n ℕ.∸ (n ℕ.∸ t)                  ≡⟨ cong (λ u → i ℕ.+ u ℕ.∸ (n ℕ.∸ t)) (sym (NP.m∸n+n≡m t≤n)) ⟩
    i ℕ.+ (n ℕ.∸ t ℕ.+ t) ℕ.∸ (n ℕ.∸ t)    ≡⟨ cong (ℕ._∸ (n ℕ.∸ t)) (solveℕ i (n ℕ.∸ t) t) ⟩
    i ℕ.+ t ℕ.+ (n ℕ.∸ t) ℕ.∸ (n ℕ.∸ t)    ≡⟨ NP.m+n∸n≡m (i ℕ.+ t) (n ℕ.∸ t) ⟩
    i ℕ.+ t                                ∎
    where
    open ≡-Reasoning
    solveℕ : ∀ x y z → x ℕ.+ (y ℕ.+ z) ≡ x ℕ.+ z ℕ.+ y
    solveℕ x y z = trans (cong (x ℕ.+_) (NP.+-comm y z)) (sym (NP.+-assoc x z y))

-- Σ_{t≤n} cₜ (C^{i+n−t})_{ab} = 0.
companion-recurrence : ∀ i a b → (series (suc n) c ⊛ (λ t → pw t a b)) (i ℕ.+ n) ≡ 0#
companion-recurrence i a b = begin
  (series (suc n) c ⊛ w) (i ℕ.+ n)
    ≡⟨ ⊛-series n c w (i ℕ.+ n) (NP.m≤n+m n i) ⟩
  sumN (suc n) (λ t → c t * w (i ℕ.+ n ℕ.∸ t))
    ≡⟨ sumN-rev n (λ t → c t * w (i ℕ.+ n ℕ.∸ t)) ⟩
  sumN (suc n) (λ t → c (n ℕ.∸ t) * w (i ℕ.+ n ℕ.∸ (n ℕ.∸ t)))
    ≡⟨ sumN-cong (suc n) (λ t t<sn → cong (λ u → c (n ℕ.∸ t) * w u) (index i t (NP.≤-pred t<sn))) ⟩
  sumN n (λ t → g t * w (i ℕ.+ t)) + c (n ℕ.∸ n) * w (i ℕ.+ n)
    ≡⟨ cong (λ x → sumN n (λ t → g t * w (i ℕ.+ t)) + x * w (i ℕ.+ n)) (trans (cong c (NP.n∸n≡0 n)) c0) ⟩
  sumN n (λ t → g t * w (i ℕ.+ t)) + 1# * w (i ℕ.+ n)
    ≡⟨ trans (+-comm _ _) (cong (_+ sumN n (λ t → g t * w (i ℕ.+ t))) (*-identityˡ _)) ⟩
  w (i ℕ.+ n) + sumN n (λ t → g t * w (i ℕ.+ t))
    ≡⟨ annihilate i a b ⟩
  0# ∎
  where
  open ≡-Reasoning
  w : Series
  w t = pw t a b

private
  sh-diag : ∀ {k} (i : Fin k) → I (inject₁ i) (fsuc i) ≡ 0#
  sh-diag fzero = refl
  sh-diag (fsuc i) = sh-diag i

  diag-sh : ∀ (i : Fin n) → C i i ≡ ng (toℕ i) * I last i
  diag-sh fzero = +-identityˡ _
  diag-sh (fsuc i) = trans (cong (_+ ng (toℕ (fsuc i)) * I last (fsuc i)) (sh-diag i)) (+-identityˡ _)

trace-companion : tr C ≡ - c 1
trace-companion = trans (sum-cong-≋ {n} (λ i → trans (diag-sh i) (cong (ng (toℕ i) *_) (I-sym last i))))
  (trans (delta-right last (λ l → ng (toℕ l)))
    (trans (cong (λ k → - g k) (toℕ-fromℕ m)) (cong (λ k → - c k) (NP.m+n∸n≡m 1 m))))
