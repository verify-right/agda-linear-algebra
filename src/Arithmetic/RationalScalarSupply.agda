{-# OPTIONS --safe --without-K #-}
-- Distinct rational scalars with explicit height bounds, and the integral moment curve.
--
-- The greedy flushing stage (Arithmetic.GreedyStepList, Arithmetic.GreedyFlush; Chen–Yuan, arXiv:2611.28474v2,
-- Lemma 3.4 as reported) needs, at step t, a list of `m + 1` pairwise distinct scalars, where m is the number of
-- constrained blocks. Over ℚ the scalars are the integers 0,1,…,m embedded as s/1 (`ColumnFlushRat.σ`).
--
-- Results.
--   * `supply m`: scalars `σ m : Fin (m+1) → ℤ` with ι(σ m i) pairwise distinct, in the form `GreedyFlush` expects
--     for any `ray`; i.e. the hypothesis `scal` of `GreedyFlush` is satisfiable over ℚ with scalar type ℤ.
--   * Height: numerator |σ m i| ≤ m, denominator ↧ ι(σ m i) = 1.
--   * Moment curve u(s) = (1, s, …, s^{d−1}) with s ∈ ℤ: entries are integers with |s^k| = |s|^k, so for
--     s = σ m i every entry is ≤ m^k ≤ (max 1 m)^{d−1}; all denominators are 1. Distinct scalars give distinct
--     curve points when d ≥ 2 (the second coordinate is s).
--
-- Count. The supply uses m + 1 scalars, exactly the count in `GreedyFlush`'s `scal`. This module makes no
-- statement comparing |F| > R with |F| > R + 1. Rational and dyadic witnesses are not identified: the scalars
-- are integers (hence dyadic), but nothing here asserts that inverses of the resulting matrices are dyadic.
module Arithmetic.RationalScalarSupply where

open import Data.Nat.Base using (ℕ; NonZero; pred; zero; suc; _≤_; _*_; _^_; _⊔_)
open import Data.Nat.Properties as ℕP using (^-monoˡ-≤; ^-monoʳ-≤; m≤m⊔n; m≤n⊔m; ≤-trans; ≤-refl; ≤-reflexive)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
open import Data.Fin.Base using (Fin; toℕ; zero; suc)
open import Data.Fin.Properties using (toℕ≤pred[n])
open import Data.Rational.Base using (ℚ; ↧_; ↥_)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
import Data.Rational.Properties as ℚP
open import Arithmetic.ColumnFlushRat using (ι; ι-injective; σ; σ-distinct; K; inverse)
open import Arithmetic.ColumnFlush K ℚP._≟_ inverse using (Distinct)

-- The scalar supply with its numerator and denominator bounds.
numerator-bound : ∀ m i → ∣ σ m i ∣ ≤ m
numerator-bound m i = toℕ≤pred[n] i

denominator-one : ∀ z → ↧ (ι z) ≡ + 1
denominator-one z = refl

-- Integer powers; s ↦ (1, s, …, s^{d−1}).
infixr 8 _^ℤ_
_^ℤ_ : ℤ → ℕ → ℤ
s ^ℤ zero = + 1
s ^ℤ suc k = s ℤ.* (s ^ℤ k)

abs-pow : ∀ s k → ∣ s ^ℤ k ∣ ≡ ∣ s ∣ ^ k
abs-pow s zero = refl
abs-pow s (suc k) = trans′ (ℤP-abs-* s (s ^ℤ k)) (cong (∣ s ∣ *_) (abs-pow s k))
  where
    open import Data.Integer.Properties as ℤP using ()
    ℤP-abs-* = ℤP.abs-*
    trans′ = Relation.Binary.PropositionalEquality.trans

-- The moment curve point of d coordinates.
moment : ∀ d → ℤ → Fin d → ℤ
moment d s k = s ^ℤ toℕ k

-- Every coordinate at s = σ m i is bounded by (max 1 m)^{d−1}.
moment-bound : ∀ d m i (k : Fin d) → ∣ moment d (σ m i) k ∣ ≤ (1 ⊔ m) ^ toℕ k
moment-bound d m i k = ≤-trans (≤-reflexive (abs-pow (σ m i) (toℕ k)))
  (^-monoˡ-≤ (toℕ k) (≤-trans (numerator-bound m i) (m≤n⊔m 1 m)))

moment-bound-max : ∀ d m i (k : Fin d) → ∣ moment d (σ m i) k ∣ ≤ (1 ⊔ m) ^ pred d
moment-bound-max d m i k = ≤-trans (moment-bound d m i k)
  (^-monoʳ-≤ (1 ⊔ m) {{nz m}} (toℕ≤pred[n] k))
  where
    nz : ∀ m → NonZero (1 ⊔ m)
    nz zero = _
    nz (suc m) = _

-- Distinct scalars give distinct curve points once d ≥ 2: coordinate 1 is s.
moment-injective : ∀ d s s′ → (∀ k → moment (suc (suc d)) s k ≡ moment (suc (suc d)) s′ k) → s ≡ s′
moment-injective d s s′ e = trans′ (sym′ (ℤ-*-identityʳ s)) (trans′ (e (suc zero)) (ℤ-*-identityʳ s′))
  where
    open import Data.Integer.Properties using () renaming (*-identityʳ to ℤ-*-identityʳ)
    trans′ = Relation.Binary.PropositionalEquality.trans
    sym′ = Relation.Binary.PropositionalEquality.sym

-- Supply in the form used by `GreedyFlush`, for an arbitrary ray operation.
supply : ∀ {V : Set} (ray : V → ℤ → V → V) m → Σ (Fin (suc m) → ℤ) (Distinct ι ray)
supply ray m = σ m , σ-distinct ray m
