{-# OPTIONS --safe --without-K #-}
-- The sharp trace bound over ℚ.
--   `ℚ-archimedean`: every rational is at most a natural number, x ≤ |numerator x|;
--   `sharp-trace-ℚ`: for P = 1 + c₁T + … + cₙTⁿ over ℚ with c₁ ∈ ℤ, q, C ≥ 1 natural and
--     |powerSum P (2j)| ≤ C·qʲ for j ≥ 1, c₁² ≤ n²q.
module Matrix.SharpTraceRational where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product.Base using (Σ; _,_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; +≤+; -≤+)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ; mkℚ; toℚᵘ; fromℚᵘ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Unnormalised.Base as ℚᵘ using (mkℚᵘ; *≤*)
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
open import Rational.IntegerEmbedding using (ι; +-homo)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid (DiscreteOrderedField.commutativeRing ℚ-field)) using (_×_)

×-ι : ∀ k → k × 1ℚ ≡ ι (+ k)
×-ι zero = refl
×-ι (suc k) = trans (cong (1ℚ ℚ.+_) (×-ι k)) (sym (+-homo (+ 1) (+ k)))

private
  ≤-abs : ∀ n → n ℤ.≤ + ℤ.∣ n ∣
  ≤-abs (+ m) = ℤP.≤-refl
  ≤-abs -[1+ m ] = -≤+

ℚ-archimedean : ∀ x → Σ ℕ (λ k → x ℚ.≤ k × 1ℚ)
ℚ-archimedean x@(mkℚ n d _) = ℤ.∣ n ∣ , subst (x ℚ.≤_) (sym (×-ι ℤ.∣ n ∣)) le
  where
  K = ℤ.∣ n ∣
  step : n ℤ.* + 1 ℤ.≤ + K ℤ.* + suc d
  step = ℤP.≤-trans (ℤP.≤-reflexive (ℤP.*-identityʳ n)) (ℤP.≤-trans (≤-abs n)
    (ℤP.≤-trans (ℤP.≤-reflexive (sym (ℤP.*-identityʳ (+ K)))) (ℤP.*-monoˡ-≤-nonNeg (+ K) (+≤+ (s≤s z≤n)))))
  le : x ℚ.≤ ι (+ K)
  le = QP.toℚᵘ-cancel-≤ (UP.≤-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (+ K) 0))) (*≤* step))

private
  R = DiscreteOrderedField.commutativeRing ℚ-field

open import Arithmetic.IntegerTransport R using (fromℕ; fromℤ)
open import Polynomial.PowerSumRecursion R using (powerSum)
open import Polynomial.LogDerivative R using (series)
open import Algebra.GraeffeGrowthBound ℚ-field using (∣_∣)
open import Matrix.TraceSquareBound ℚ-field using (_^_)
open import Matrix.SharpTraceIntegral ℚ-field using (sharp-trace-integral)

sharp-trace-ℚ : (m : ℕ) (c : ℕ → ℚ) (c0 : c 0 ≡ 1ℚ) →
  (z : ℤ) → c 1 ≡ fromℤ z → (Q Cn : ℕ) →
  (∀ j → ∣ powerSum (series (suc (suc m)) c) (2 ℕ.* suc j) ∣ ℚ.≤ fromℕ (suc Cn) ℚ.* fromℕ (suc Q) ^ suc j) →
  c 1 ℚ.* c 1 ℚ.≤ fromℕ (suc m ℕ.* suc m ℕ.* suc Q)
sharp-trace-ℚ m c c0 z c1 Q Cn hyp = sharp-trace-integral m c c0 z c1 Q Cn hyp ℚ-archimedean
