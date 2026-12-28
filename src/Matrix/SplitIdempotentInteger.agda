{-# OPTIONS --safe --without-K #-}
-- The idempotent E = [[2, −1], [2, −1]] over ℤ splits through ℤ¹: i = (1, 1)ᵀ, p = (2, −1) satisfy p · i = 1 and
-- i · p = E, so `Matrix.SplitIdempotent` applies: E is idempotent and i is the equalizer of E and I.
module Matrix.SplitIdempotentInteger where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.Bundles using (CommutativeRing)
private R = CommutativeRing.semiring ZP.+-*-commutativeRing
open import Matrix.Base R using (Matrix; _·_; I; _≋_; ≋-sym; ≋-trans; ·-cong)
import Matrix.SplitIdempotent R as SI

i : Matrix 2 1
i _ _ = + 1

p : Matrix 1 2
p _ zero = + 2
p _ (suc _) = -[1+ 0 ]

E : Matrix 2 2
E _ zero = + 2
E _ (suc _) = -[1+ 0 ]

p·i : p · i ≋ I
p·i zero zero = refl

i·p : i · p ≋ E
i·p zero zero = refl
i·p zero (suc zero) = refl
i·p (suc zero) zero = refl
i·p (suc zero) (suc zero) = refl

E-idem : E · E ≋ E
E-idem = ≋-trans (·-cong (≋-sym i·p) (≋-sym i·p)) (≋-trans (SI.e-idem i p p·i) i·p)
