{-# OPTIONS --safe --without-K #-}
-- Transport of `Matrix.PointCountPowerSum.power-sum-ℤ` along ι : ℤ → ℚ, in the form of the hypothesis
-- `power-sum` of `Curves.SharpTraceHyperelliptic`:
--   powerSum (series (suc M) c) (suc r) ≡ ι ((suc Q ^ suc r + 1) ⊖ N (suc r))   for c n = ι (Lcoeff n).
-- ι is a ring homomorphism (`Rational.IntegerEmbedding.isRingHomomorphism`), and power sums commute with ring
-- homomorphisms (`Polynomial.PowerSumMap.powerSum-map`).
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_)
open import Data.Integer.Base as ℤ using (ℤ; _⊖_)
open import Data.Rational.Base as ℚ using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Rational.IntegerEmbedding using (ι)

module Matrix.PointCountPowerSumRational (Lcoeff : ℕ → ℤ) (c : ℕ → ℚ) (c≡ : ∀ n → c n ≡ ι (Lcoeff n))
  (M : ℕ) where

import Data.Integer.Properties as ℤP
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)
import Matrix.OrderedSymmetricForm as OSF
open import Rational.IntegerEmbedding using (isRingHomomorphism)
private
  R = OSF.DiscreteOrderedField.commutativeRing ℚ-field
import Polynomial.PowerSumRecursion ℤP.+-*-commutativeRing as PZ
import Polynomial.PowerSumRecursion R as PQ
import Polynomial.LogDerivative ℤP.+-*-commutativeRing as LZ
import Polynomial.LogDerivative R as LQ
import Polynomial.Map ℤP.+-*-commutativeRing R ι isRingHomomorphism as Map
import Polynomial.PowerSumMap ℤP.+-*-commutativeRing R ι isRingHomomorphism as PSM

-- ι maps the truncated series of Lcoeff to that of c.
series-ι : ∀ N (a : ℕ → ℤ) (b : ℕ → ℚ) → (∀ n → b n ≡ ι (a n)) → LQ.series N b ≡ Map.mapP (LZ.series N a)
series-ι ℕ.zero a b e = refl
series-ι (suc N) a b e = cong₂′ (e 0) (series-ι N (λ n → a (suc n)) (λ n → b (suc n)) (λ n → e (suc n)))
  where cong₂′ : ∀ {x y xs ys} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
        cong₂′ refl refl = refl

-- powerSum over ℚ of the series of c is ι of the powerSum over ℤ.
powerSum-ι : ∀ r → PQ.powerSum (LQ.series (suc M) c) r ≡ ι (PZ.powerSum (LZ.series (suc M) Lcoeff) r)
powerSum-ι r = trans (cong (λ L → PQ.powerSum L r) (series-ι (suc M) Lcoeff c c≡)) (PSM.powerSum-map (LZ.series (suc M) Lcoeff) r)

-- The hypothesis `power-sum` of `Curves.SharpTraceHyperelliptic`, from the identity over ℤ.
power-sum-ℚ : ∀ Q r (N : ℕ) → PZ.powerSum (LZ.series (suc M) Lcoeff) (suc r) ≡ (suc Q ^ suc r + 1) ⊖ N →
  PQ.powerSum (LQ.series (suc M) c) (suc r) ≡ ι ((suc Q ^ suc r + 1) ⊖ N)
power-sum-ℚ Q r N ps = trans (powerSum-ι (suc r)) (cong ι ps)
