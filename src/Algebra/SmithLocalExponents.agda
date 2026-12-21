{-# OPTIONS --safe --without-K #-}
-- Local Smith exponents: the π-adic valuations of the pivots of a Smith form.
--
-- Over a ring with a uniformizer π (`Algebra.UniformizerValuation`), a Smith
-- form with pivots d₀ ∥ d₁ ∥ … has exponents eᵢ = v(dᵢ). This module proves:
--   * `exponent-assoc`: associates have equal valuation, so the exponents of
--     two Smith forms of one matrix agree wherever the pivots are nonzero
--     (the pivots are determined up to units, `Algebra.SmithDivisors.associate`);
--   * `factor-chain`: the pivot sequence satisfies dᵢ ∥ dᵢ₊₁ at every index;
--   * `exponent-monotone`: e₀ ≤ e₁ ≤ …;
--   * `exponent-sum-invariant`: partial sums of exponents do not change under
--     change of presentation (U·A·V = A′ with U, V invertible);
--   * `valuation-product`: v(d₀⋯d_{k−1}) = e₀ + ⋯ + e_{k−1}, the valuation of
--     the k-th determinantal divisor.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7 and Ch. XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SmithLocalExponents {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Algebra.UniformizerValuation R
open import Algebra.SmithDivisors R using (factor; prefix; product; associate)
import Algebra.SmithShape R as S
open S using (_∥_; Smith)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Fin.Base using (zero)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.Equivalence R using (Equivalent; eq-trans)

module _ (U : Uniformizer) where
  open Uniformizer U

  -- Associates have the same valuation.
  exponent-assoc : ∀ {x y} (x≢0 : ¬ (x ≈ 0#)) (y≢0 : ¬ (y ≈ 0#)) →
    x ∥ y → y ∥ x → valuation U x x≢0 P.≡ valuation U y y≢0
  exponent-assoc x≢0 y≢0 xy yx = ℕP.≤-antisym
    (valuation-dvd U _ _ x≢0 y≢0 xy) (valuation-dvd U _ _ y≢0 x≢0 yx)

  -- Equal elements have equal valuation.
  exponent-cong : ∀ {x y} (x≢0 : ¬ (x ≈ 0#)) (y≢0 : ¬ (y ≈ 0#)) →
    x ≈ y → valuation U x x≢0 P.≡ valuation U y y≢0
  exponent-cong x≢0 y≢0 e = exponent-assoc x≢0 y≢0 (1# , trans (sym e) (sym (*-identityʳ _)))
    (1# , trans e (sym (*-identityʳ _)))

  -- The valuation of a product of nonzero factors is the sum of the valuations.
  vsum : (g : ℕ → Carrier) (k : ℕ) → (∀ i → i < k → ¬ (g i ≈ 0#)) → ℕ
  vsum g zero nz = 0
  vsum g (suc k) nz = valuation U (g 0) (nz 0 (s≤s z≤n)) ℕ.+
    vsum (λ i → g (suc i)) k (λ i lt → nz (suc i) (s≤s lt))

  product-nz : ∀ g k (nz : ∀ i → i < k → ¬ (g i ≈ 0#)) → ¬ (product g k ≈ 0#)
  product-nz g zero nz e = π≢0 (trans (sym (*-identityʳ π)) (trans (*-congˡ e) (zeroʳ π)))
  product-nz g (suc k) nz = *-nz U (nz 0 (s≤s z≤n)) (product-nz _ k (λ i lt → nz (suc i) (s≤s lt)))

  valuation-product : ∀ g k (nz : ∀ i → i < k → ¬ (g i ≈ 0#)) →
    valuation U (product g k) (product-nz g k nz) P.≡ vsum g k nz
  valuation-product g zero nz = valuation-one U (product-nz g zero nz)
  valuation-product g (suc k) nz =
    P.trans (valuation-mul U (g 0) (product _ k) (nz 0 (s≤s z≤n)) (product-nz _ k (λ i lt → nz (suc i) (s≤s lt))))
      (P.cong (valuation U (g 0) (nz 0 (s≤s z≤n)) ℕ.+_) (valuation-product _ k (λ i lt → nz (suc i) (s≤s lt))))

  -- Compare the sums directly from divisibility of the two products.
  vsum-dvd : ∀ {g h} k (ng : ∀ i → i < k → ¬ (g i ≈ 0#))
    (nh : ∀ i → i < k → ¬ (h i ≈ 0#)) →
    product g k ∥ product h k → vsum g k ng ≤ vsum h k nh
  vsum-dvd k ng nh d = P.subst₂ _≤_ (valuation-product _ k ng) (valuation-product _ k nh)
    (valuation-dvd U _ _ (product-nz _ k ng) (product-nz _ k nh) d)

  vsum-assoc : ∀ {g h} k (ng : ∀ i → i < k → ¬ (g i ≈ 0#))
    (nh : ∀ i → i < k → ¬ (h i ≈ 0#)) →
    (product g k ∥ product h k) × (product h k ∥ product g k) →
    vsum g k ng P.≡ vsum h k nh
  vsum-assoc k ng nh d = ℕP.≤-antisym
    (vsum-dvd k ng nh (proj₁ d)) (vsum-dvd k nh ng (proj₂ d))

-- The pivot sequence is a divisibility chain, at every index.
factor-chain : ∀ {m n} {A : Matrix m n} (s : Smith A) i → factor s i ∥ factor s (suc i)
factor-chain (S.no-rows A) i = S.∥-refl
factor-chain (S.no-cols A) i = S.∥-refl
factor-chain (S.zeros A z) i = S.∥-refl
factor-chain (S.pivot d B nz e dv s) (suc i) = factor-chain s i
factor-chain (S.pivot d B nz e dv s) zero = first s dv
  where
  first : ∀ {m n} {B : Matrix m n} (s : Smith B) → (∀ i j → d ∥ B i j) → d ∥ factor s 0
  first (S.no-rows B) dv = 0# , sym (zeroʳ d)
  first (S.no-cols B) dv = 0# , sym (zeroʳ d)
  first (S.zeros B z) dv = 0# , sym (zeroʳ d)
  first (S.pivot d′ B′ nz′ e′ dv′ s′) dv with dv zero zero
  ... | x , f = x , trans (sym (e′ zero zero)) f

module _ (U : Uniformizer) where

  -- e₀ ≤ e₁ ≤ …: the local exponents increase along the chain.
  exponent-monotone : ∀ {m n} {A : Matrix m n} (s : Smith A) i
    (nz₀ : ¬ (factor s i ≈ 0#)) (nz₁ : ¬ (factor s (suc i) ≈ 0#)) →
    valuation U (factor s i) nz₀ ≤ valuation U (factor s (suc i)) nz₁
  exponent-monotone s i nz₀ nz₁ = valuation-dvd U _ _ nz₀ nz₁ (factor-chain s i)

  -- The valuation of the k-th determinantal divisor is the sum of the
  -- first k local exponents.
  valuation-prefix : ∀ {m n} {A : Matrix m n} (s : Smith A) k
    (nz : ∀ i → i < k → ¬ (factor s i ≈ 0#)) →
    valuation U (prefix s k) (product-nz U (factor s) k nz) P.≡ vsum U (factor s) k nz
  valuation-prefix s k nz = valuation-product U (factor s) k nz

  -- Two Smith forms of one matrix have equal partial sums of exponents.
  exponent-sum-unique : ∀ {m n} {A : Matrix m n} (r r′ : S.Result A) k (p : k ≤ m) (q : k ≤ n)
    (nz : ∀ i → i < k → ¬ (factor (S.Result.normal r) i ≈ 0#))
    (nz′ : ∀ i → i < k → ¬ (factor (S.Result.normal r′) i ≈ 0#)) →
    vsum U (factor (S.Result.normal r) ) k nz P.≡ vsum U (factor (S.Result.normal r′)) k nz′
  exponent-sum-unique r r′ k p q nz nz′ =
    vsum-assoc U k nz nz′ (associate r r′ k p q)

  -- Change of presentation: equivalent matrices (U·A·V = A′, U, V invertible)
  -- have equal partial sums of local exponents, so the length of the
  -- presented module does not depend on the presentation.
  exponent-sum-invariant : ∀ {m n} {A A′ : Matrix m n} → Equivalent A A′ →
    (r : S.Result A) (r′ : S.Result A′) (k : ℕ) (p : k ≤ m) (q : k ≤ n)
    (nz : ∀ i → i < k → ¬ (factor (S.Result.normal r) i ≈ 0#))
    (nz′ : ∀ i → i < k → ¬ (factor (S.Result.normal r′) i ≈ 0#)) →
    vsum U (factor (S.Result.normal r)) k nz P.≡ vsum U (factor (S.Result.normal r′)) k nz′
  exponent-sum-invariant e r r′ k p q nz nz′ =
    exponent-sum-unique r r″ k p q nz nz′
    where
    r″ : S.Result _
    r″ = record { D = S.Result.D r′ ; equivalent = eq-trans e (S.Result.equivalent r′) ; normal = S.Result.normal r′ }
