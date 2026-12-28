{-# OPTIONS --safe --without-K #-}

-- Joint eigenvectors with different eigenvalues are linearly independent.
--
-- Let X_m be linear operators on functions A → ℚ and let w_0, …, w_{N−1} be nonzero functions with
-- X_m w_i = c_i(m) w_i for all m.  If c_i ≠ c_j for i ≠ j, then the w_i are independent (`eigenvectors-independent`).
-- Hypotheses are positive: an m with c_i(m) ≠ c_j(m) and a point where w_i is not 0 are given.
--
-- Proof.  Let Σ_i q_i w_i = 0.  Then q_k w_k = − Σ_{i ≠ k} q_i w_i is a joint eigenvector with eigenvalues c_k in the
-- span of the w_i with i ≠ k.  By `JointEigenvectorProjection.project` it is a combination of those with
-- c_i = c_k.  There are none, so q_k w_k = 0.
--
-- Reference: S. Axler, Linear Algebra Done Right, 4th ed. (2024), 5.11, https://linear.axler.net/.

module Arithmetic.JointEigenvectorIndependence where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; punchIn)
open import Data.Fin.Properties using (punchInᵢ≢i)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₂; [_,_]′)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong)

open import Arithmetic.FunctionBasis using (Independent; combine; combine-spanned)
open import Arithmetic.JointEigenvectorProjection
  using (Linear; linearCombination; Spanned; spanned-cong; spanned-*; project; Matching)

private
  module Q = Sum QP.+-0-commutativeMonoid

  isolate : ∀ x r → x ≡ (x ℚ.+ r) ℚ.+ ℚ.- 1ℚ ℚ.* r
  isolate = solve-∀

  exchange : ∀ q c x → q ℚ.* (c ℚ.* x) ≡ c ℚ.* (q ℚ.* x)
  exchange = solve-∀

module _ {A M : Set} (X : M → (A → ℚ) → A → ℚ) (linear : ∀ m → Linear (X m)) where

  private
    module Step {N : ℕ} (w : Fin (suc N) → A → ℚ) (c : Fin (suc N) → M → ℚ)
                (eigen : ∀ i m a → X m (w i) a ≡ c i m ℚ.* w i a)
                (separated : ∀ i j → i ≢ j → ∃ λ m → c i m ≢ c j m)
                (q : Fin (suc N) → ℚ) (vanishes : ∀ a → combine w q a ≡ 0ℚ) (k : Fin (suc N)) where

      others : Fin N → A → ℚ
      others = w ∘ punchIn k

      h : A → ℚ
      h a = q k ℚ.* w k a

      h-eigen : ∀ m a → X m h a ≡ c k m ℚ.* h a
      h-eigen m a = trans (Linear.mul (linear m) (q k) (w k) a)
        (trans (cong (q k ℚ.*_) (eigen k m a)) (exchange (q k) (c k m) (w k a)))

      rest : A → ℚ
      rest = combine others (q ∘ punchIn k)

      h-rest : ∀ a → h a ≡ ℚ.- 1ℚ ℚ.* rest a
      h-rest a = trans (isolate (h a) (rest a))
        (trans (cong (ℚ._+ ℚ.- 1ℚ ℚ.* rest a) (trans (sym (Q.sum-remove {i = k} (λ i → q i ℚ.* w i a))) (vanishes a)))
          (QP.+-identityˡ (ℚ.- 1ℚ ℚ.* rest a)))

      h-spanned : Spanned others h
      h-spanned = spanned-cong others h-rest (spanned-* others (ℚ.- 1ℚ) (combine-spanned others (q ∘ punchIn k)))

      apart : ∀ i → ∃ λ m → c (punchIn k i) m ≢ c k m
      apart i = separated (punchIn k i) k (punchInᵢ≢i k i)

      h-zero : ∀ a → h a ≡ 0ℚ
      h-zero = conclude (project X linear others (c ∘ punchIn k) (eigen ∘ punchIn k) (c k) (inj₂ ∘ apart) h h-eigen h-spanned)
        where
        conclude : (∃ λ l → Matching X linear others (c ∘ punchIn k) (eigen ∘ punchIn k) (c k) (inj₂ ∘ apart) l ×
          ∀ a → h a ≡ linearCombination others l a) → ∀ a → h a ≡ 0ℚ
        conclude ([]          , _        , e) = e
        conclude ((_ , i) ∷ _ , same ∷ _ , _) = ⊥-elim (proj₂ (apart i) (same (proj₁ (apart i))))

  eigenvectors-independent : ∀ {N : ℕ} (w : Fin N → A → ℚ) (c : Fin N → M → ℚ) →
    (∀ i m a → X m (w i) a ≡ c i m ℚ.* w i a) → (∀ i j → i ≢ j → ∃ λ m → c i m ≢ c j m) →
    (∀ i → ∃ λ a → w i a ≢ 0ℚ) → Independent w
  eigenvectors-independent {zero}  w c eigen separated nonzero q vanishes ()
  eigenvectors-independent {suc N} w c eigen separated nonzero q vanishes k =
    [ id , ⊥-elim ∘ proj₂ (nonzero k) ]′
      (QP.p*q≡0⇒p≡0∨q≡0 {q k} (Step.h-zero w c eigen separated q vanishes k (proj₁ (nonzero k))))
