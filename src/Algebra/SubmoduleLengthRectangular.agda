{-# OPTIONS --safe --without-K #-}
-- Local exponents of [G ; D] for a rectangular Smith form D.
--
-- Let D (m × n, n ≤ m) be a Smith form with pivots dᵢ = `factor` and π^{eᵢ} ∣ dᵢ for a
-- nondecreasing e. For G of size k × n, a Smith form of [G ; D] has exponent sum
-- (over its first n pivots) at least e₀ + … + e_{n−k−1} (`stack-exponents-≥-rect`).
-- The rows of D are scaled unit rows (`Algebra.SmithEntries.smith-entry`), so
-- `Algebra.StackedMinorBound.scaled-minor-divides` applies, and
-- `Algebra.SmithDivisors.Divisors.greatest` turns the divisibility of all n × n minors
-- into a bound on the product of the first n pivots.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7 and Ch. XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.SubmoduleLengthRectangular {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.BlockCat semiring using (vcat; fin-cases)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithShape R using (Smith)
open import Algebra.SmithDivisors R using (factor; module Divisors)
open import Algebra.UniformizerValuation R using (Uniformizer; divides⇒≤; Dvd; πpow)
open import Algebra.SmithLocalExponents R using (vsum; valuation-product; product-nz)
open import Algebra.StackedMinorBound R using (scaled-minor-divides)
open import Algebra.SmithEntries R using (δ; smith-entry)
open import Fin.ExponentSums using (shift; shift-lt; shift-ge)
open import Fin.InjectiveSum using (Σ)

module _ (U : Uniformizer) {k m n : ℕ} {Dm : Matrix m n} (sm : Smith Dm) (G : Matrix k n) (e : ℕ → ℕ)
  (mono : ∀ a b → a ≤ b → e a ≤ e b) (hf : ∀ i → Dvd (πpow U (e i)) (factor sm i)) where

  private
    pw = πpow U
    sc : Fin (k +ℕ m) → Carrier
    sc = [ (λ _ → 1#) , (λ a → factor sm (toℕ a)) ] ∘ splitAt k
    C : Matrix (k +ℕ m) n
    C r v = [ (λ b → G b v) , (λ a → δ a v) ] (splitAt k r)

    entry : ∀ r v → vcat G Dm r v ≈ sc r * C r v
    entry r v = go (splitAt k r)
      where
      go : ∀ w → [ (λ b → G b v) , (λ a → Dm a v) ] w ≈ [ (λ _ → 1#) , (λ a → factor sm (toℕ a)) ] w * [ (λ b → G b v) , (λ a → δ a v) ] w
      go (inj₁ b) = sym (*-identityˡ _)
      go (inj₂ a) = smith-entry sm a v

    hs : ∀ x → Dvd (pw (shift e k (toℕ x))) (sc x)
    hs = fin-cases k m _ left right
      where
      left : ∀ b → Dvd (pw (shift e k (toℕ (b ↑ˡ m)))) (sc (b ↑ˡ m))
      left b rewrite FP.toℕ-↑ˡ b m | shift-lt e k (toℕ b) (FP.toℕ<n b) | FP.splitAt-↑ˡ k b m = 1# , sym (*-identityʳ 1#)
      right : ∀ a → Dvd (pw (shift e k (toℕ (k ↑ʳ a)))) (sc (k ↑ʳ a))
      right a rewrite FP.toℕ-↑ʳ k a | shift-ge e k (toℕ a) | FP.splitAt-↑ʳ k m a = hf (toℕ a)

  stack-exponents-≥-rect : n ≤ m → (t : S.Result (vcat G Dm))
    (nz′ : ∀ i → i < n → ¬ (factor (S.Result.normal t) i ≈ 0#)) →
    Σ n (λ x → shift e k (toℕ x)) ≤ vsum U (factor (S.Result.normal t)) n nz′
  stack-exponents-≥-rect nm t nz′ =
    P.subst (Σ n (λ x → shift e k (toℕ x)) ≤_) (valuation-product U _ n nz′)
      (divides⇒≤ U _ (product-nz U _ n nz′) _
        (Divisors.greatest t (NP.≤-trans nm (NP.m≤n+m m k)) NP.≤-refl _
          (scaled-minor-divides U k (vcat G Dm) C sc entry e mono hs)))
