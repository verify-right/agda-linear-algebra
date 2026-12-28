{-# OPTIONS --safe --without-K #-}
-- Arithmetic tensor geometry, Theorem 2.1, upper bound on the minor.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
-- Work with mean squared energy so that √s need never be rational.
module Matrix.RelativeDeterminant where

open import Data.Integer.Base using (+_)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; ∣_∣; _≤_; _<_; positive; nonNegative)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.RationalAMGM using (ν; ν-mono; qpow; qpow-*; qpow-pos; qpow-mono)
open import Algebra.RationalOrder using (square-nonneg)
open import Matrix.FrobeniusTriangle
open import Matrix.Determinant Q.+-*-commutativeRing using (det)
open import Matrix.DeterminantBound using (det-bound)
open import Ring.IntegerSolver Q.+-*-commutativeRing using (con; solve; _:=_; _:+_; _:*_; :-_)

private
  mul : ∀ {x y z} → 0ℚ ≤ x → y ≤ z → x * y ≤ x * z
  mul {x} p = Q.*-monoˡ-≤-nonNeg x {{nonNegative p}}

  unsquare : ∀ {x y} → 0ℚ ≤ y → x * x ≤ y * y → x ≤ y
  unsquare {x} {y} p h = Q.≮⇒≥ λ lt →
    Q.≤⇒≯ h (Q.≤-<-trans (mul p (Q.<⇒≤ lt)) (Q.*-monoˡ-<-pos x {{positive (Q.≤-<-trans p lt)}} lt))

-- Expand ‖⟨P,Q⟩P − uQ‖² ≥ 0 and cancel u. This includes t = 0.
relative-ip : ∀ {m n} (P Q : Mat m n) u t → 0ℚ < u → 0ℚ ≤ t →
  frob P ≤ u → frob Q ≤ u * (t * t) → ip P Q ≤ u * t
relative-ip P Q u t pos nn hp hq = unsquare
  (Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ u))) (mul up nn))
  (Q.*-cancelˡ-≤-pos u {{positive pos}} (Q.≮⇒≥ λ lt → Q.≤⇒≯ bound (Q.+-mono-≤-< (Q.≤-refl {a}) lt)))
  where
  up = Q.<⇒≤ pos
  x = ip P Q
  a = u * (x * x)
  bound : a + a ≤ a + u * ((u * t) * (u * t))
  bound = Q.≤-trans (Q.≤-reflexive (solve 2 (λ u x →
      u :* (x :* x) :+ u :* (x :* x) := u :* x :* (x :+ x)) refl u x))
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ _)))
    (Q.≤-trans (Q.+-mono-≤ (qsum2-nonneg _ (λ i j → square-nonneg (x * P i j - u * Q i j))) Q.≤-refl)
    (Q.≤-trans (Q.≤-reflexive (square-identity u x P Q))
    (Q.≤-trans (Q.+-mono-≤ (mul (square-nonneg x) hp) (mul (square-nonneg u) hq))
      (Q.≤-reflexive (cong₂ _+_ (Q.*-comm (x * x) u)
        (solve 2 (λ u t → u :* u :* (u :* (t :* t)) := u :* (u :* t :* (u :* t))) refl u t)))))))

relative-det : ∀ {s} (P E M : Mat s s) t → 0ℚ ≤ t →
  frob P ≤ ν s → frob E ≤ ν s * (t * t) → (∀ i j → M i j ≡ P i j - E i j) →
  ∣ det M ∣ ≤ qpow (1ℚ + t) s
relative-det {zero} P E M t nn hp he eq = Q.≤-refl
relative-det {s@(suc k)} P E M t nn hp he eq = unsquare
  (Q.<⇒≤ (qpow-pos (Q.<-≤-trans (Q.positive⁻¹ 1ℚ)
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 1ℚ))) (Q.+-mono-≤ Q.≤-refl nn))) s))
  (Q.≤-trans (Q.≤-reflexive (trans (sym (Q.∣p*q∣≡∣p∣*∣q∣ d d)) (Q.0≤p⇒∣p∣≡p (square-nonneg d))))
    (Q.*-cancelˡ-≤-pos (qpow u s) {{positive (qpow-pos pos s)}} upper))
  where
  d = det M
  u = ν s
  v = 1ℚ + t
  pos : 0ℚ < u
  pos = Q.<-≤-trans (Q.positive⁻¹ 1ℚ) (ν-mono {1} {s} (N.s≤s N.z≤n))
  F : Mat s s
  F i j = - E i j
  hf : frob F ≤ u * (t * t)
  hf = Q.≤-trans (Q.≤-reflexive (qsum2-cong (λ i j →
    solve 1 (λ x → :- x :* :- x := x :* x) refl (E i j)))) he
  cross = relative-ip P F u t pos nn hp hf
  energy : frob M ≤ u * (v * v)
  energy = Q.≤-trans (Q.≤-reflexive (trans (qsum2-cong (λ i j → cong₂ _*_ (eq i j) (eq i j))) (frob-add P F)))
    (Q.≤-trans (Q.+-mono-≤ (Q.+-mono-≤ hp hf) (Q.+-mono-≤ cross cross))
      (Q.≤-reflexive (solve 2 (λ u t → u :+ u :* (t :* t) :+ (u :* t :+ u :* t) := u :* ((con (+ 1) :+ t) :* (con (+ 1) :+ t))) refl u t)))
  upper : qpow u s * (d * d) ≤ qpow u s * (qpow v s * qpow v s)
  upper = Q.≤-trans (det-bound M) (Q.≤-trans
    (qpow-mono (qsum2-nonneg _ (λ i j → square-nonneg (M i j))) energy s)
    (Q.≤-reflexive (trans (qpow-* u (v * v) s) (cong (qpow u s *_) (qpow-* v v s)))))
