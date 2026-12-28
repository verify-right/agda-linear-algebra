{-# OPTIONS --safe --without-K #-}
-- Determinant bound over ℚ without square roots.
--
-- For an s×s matrix A over ℚ with squared Frobenius norm ‖A‖² = ∑ᵢⱼ Aᵢⱼ²,
--   s^s · det(A)² ≤ (‖A‖²)^s.                                   (`det-bound`)
-- Proof: Hadamard's inequality det(A)² ≤ ∏ᵢ ‖rowᵢ A‖² (`Matrix.Hadamard`), then AM–GM
-- s^s ∏ᵢ xᵢ ≤ (∑ᵢ xᵢ)^s for the squared row norms xᵢ (`Algebra.RationalAMGM.amgm-ℚ`).
module Matrix.DeterminantBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Function.Base using (_∘_)
import Algebra.RationalOrder as QO
open import Algebra.RationalAMGM using (ν; qsum; qprod; qpow; qpow-nonneg; amgm-ℚ; qsum-cong; ν-mono; qpow-mono)
open import Matrix.Determinant QP.+-*-commutativeRing using (det; Row)
import Matrix.HadamardField
open import Matrix.FrobeniusTriangle using (frob; frob-triangle; qsum2-cong; qsum2-nonneg)

private
  zero-or-unit : ∀ p → p ≡ 0ℚ ⊎ Σ ℚ (λ q → p ℚ.* q ≡ 1ℚ)
  zero-or-unit p with p QP.≟ 0ℚ
  ... | yes e = inj₁ e
  ... | no ne = inj₂ (ℚ.1/_ p {{ℚ.≢-nonZero ne}} , QP.*-inverseʳ p {{ℚ.≢-nonZero ne}})

private module HQ = Matrix.HadamardField QP.+-*-commutativeRing QO.ordered QO.square-nonneg QP.≤-antisym zero-or-unit


private
  norms-qprod : ∀ {d k} (A : Fin d → Row k) → HQ.norms (tabulate A) ≡ qprod (λ i → HQ.dot (A i) (A i))
  norms-qprod {zero} A = refl
  norms-qprod {suc d} A = cong (HQ.dot (A zero) (A zero) ℚ.*_) (norms-qprod (A ∘ suc))

  dot-nonneg : ∀ {n} (r : Row n) → 0ℚ ≤ HQ.dot r r
  dot-nonneg {zero} r = QP.≤-refl
  dot-nonneg {suc n} r = QP.+-mono-≤ (QO.square-nonneg (r zero)) (dot-nonneg (r ∘ suc))

-- Squared Frobenius norm and squared row norms.
frob-rows : ∀ {s} (A : Fin s → Row s) → frob A ≡ qsum (λ i → HQ.dot (A i) (A i))
frob-rows A = refl

-- s^s · det(A)² ≤ ‖A‖^{2s}.
det-bound : ∀ {s} (A : Fin s → Row s) → qpow (ν s) s ℚ.* (det A ℚ.* det A) ≤ qpow (frob A) s
det-bound {s} A = QP.≤-trans
  (QP.≤-trans
    (QP.*-monoˡ-≤-nonNeg (qpow (ν s) s) {{nonNegative (qpow-nonneg (ν-mono {0} {s} ℕ.z≤n) s)}}
      (subst₂ _≤_ refl (norms-qprod A) (HQ.hadamard HQ.projection A)))
    (amgm-ℚ s (λ i → HQ.dot (A i) (A i)) (λ i → dot-nonneg (A i))))
  (QP.≤-reflexive (cong (λ t → qpow t s) (sym (frob-rows A))))

------------------------------------------------------------------------
-- Perturbation form

-- Denominator-cleared bound for M = P + Q with rational certificates
-- ‖P‖² ≤ a², ‖Q‖² ≤ b² (a, b > 0):   s^s · det(M)² ≤ ((a+b)²)^s.
-- Equivalently |det M| ≤ ((a+b)/√s)^s.
det-bound-sum : ∀ {s} (P Q M : Fin s → Row s) (a b : ℚ) → 0ℚ < a → 0ℚ < b →
  frob P ≤ a ℚ.* a → frob Q ≤ b ℚ.* b → (∀ i j → M i j ≡ P i j ℚ.+ Q i j) →
  qpow (ν s) s ℚ.* (det M ℚ.* det M) ≤ qpow ((a ℚ.+ b) ℚ.* (a ℚ.+ b)) s
det-bound-sum {s} P Q M a b 0<a 0<b fP fQ eq = QP.≤-trans (det-bound M)
  (qpow-mono (qsum2-nonneg _ (λ i j → QO.square-nonneg (M i j))) frob-M s)
  where
  frob-M : frob M ≤ (a ℚ.+ b) ℚ.* (a ℚ.+ b)
  frob-M = QP.≤-trans (QP.≤-reflexive (qsum2-cong (λ i j → cong₂ ℚ._*_ (eq i j) (eq i j))))
             (frob-triangle a b P Q 0<a 0<b fP fQ)

-- The same bound for M = P − Q.
det-bound-diff : ∀ {s} (P Q M : Fin s → Row s) (a b : ℚ) → 0ℚ < a → 0ℚ < b →
  frob P ≤ a ℚ.* a → frob Q ≤ b ℚ.* b → (∀ i j → M i j ≡ P i j ℚ.- Q i j) →
  qpow (ν s) s ℚ.* (det M ℚ.* det M) ≤ qpow ((a ℚ.+ b) ℚ.* (a ℚ.+ b)) s
det-bound-diff P Q M a b 0<a 0<b fP fQ eq = det-bound-sum P (λ i j → ℚ.- Q i j) M a b 0<a 0<b fP
  (QP.≤-trans (QP.≤-reflexive (qsum2-cong (λ i j → neg-sq (Q i j)))) fQ) eq
  where
  neg-sq : ∀ q → ℚ.- q ℚ.* ℚ.- q ≡ q ℚ.* q
  neg-sq = solve 1 (λ q → :- q :* :- q := q :* q) refl
    where open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:*_; :-_)
