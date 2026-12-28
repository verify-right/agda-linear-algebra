{-# OPTIONS --safe --without-K #-}

-- Finite independent families of rational functions: coordinates and matrices.
--
-- Let w_0, …, w_{N−1} : A → ℚ.  `combine w q` is the function Σ_i q_i w_i, and the family is independent if
-- Σ_i q_i w_i = 0 implies q = 0.  Results:
--   * `coordinates`, `coordinates-value`, `coordinates-unique`: a function in the span of an independent
--     family has exactly one coordinate vector;
--   * a map φ : A → A acts on functions by f ↦ f ∘ φ.  A matrix M represents φ on the family if
--     w_i ∘ φ = Σ_j M_ij w_j for all i (`Represents`).  Row i holds the coordinates of the image of w_i;
--   * `represents-id`, `represents-∘`: the identity matrix represents the identity, and if M represents φ and
--     N represents ψ then M · N represents φ ∘ ψ;
--   * `represents-unique`: an independent family has at most one matrix for each φ.
-- So equal maps have equal matrices, and relations between maps become relations between matrices.
--
-- Reference: S. Axler, Linear Algebra Done Right, 4th ed. (2024), 2.28 (criterion for a basis) and 3.43 (matrix of
-- a product), https://linear.axler.net/.

module Arithmetic.FunctionBasis where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Arithmetic.JointEigenvectorProjection
  using (linearCombination; Spanned; spanned-0; spanned-term; spanned-+; spanned-*)
open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; sum; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; delta-left)

private
  module Q = Sum QP.+-0-commutativeMonoid

  cancel-difference : ∀ x y → (x ℚ.+ ℚ.- 1ℚ ℚ.* y) ℚ.+ y ≡ x
  cancel-difference = solve-∀

  distribute : ∀ x y z → (x ℚ.+ ℚ.- 1ℚ ℚ.* y) ℚ.* z ≡ x ℚ.* z ℚ.+ ℚ.- 1ℚ ℚ.* (y ℚ.* z)
  distribute = solve-∀

  self-difference : ∀ x → x ℚ.+ ℚ.- 1ℚ ℚ.* x ≡ 0ℚ
  self-difference = solve-∀

  term-value : ∀ d q x → (d ℚ.* q) ℚ.* x ≡ q ℚ.* (d ℚ.* x)
  term-value = solve-∀

module _ {A : Set} {N : ℕ} (w : Fin N → A → ℚ) where

  -- Σ_i q_i w_i
  combine : (Fin N → ℚ) → A → ℚ
  combine q a = sum (λ i → q i ℚ.* w i a)

  Independent : Set
  Independent = ∀ q → (∀ a → combine q a ≡ 0ℚ) → ∀ i → q i ≡ 0ℚ

  combine-cong : ∀ {p q : Fin N → ℚ} → (∀ i → p i ≡ q i) → ∀ a → combine p a ≡ combine q a
  combine-cong e a = Q.sum-cong-≗ (λ i → cong (ℚ._* w i a) (e i))

  ----------------------------------------------------------------------
  -- Coordinates

  -- the coefficient of w_i in a list of terms
  coefficients : List (ℚ × Fin N) → Fin N → ℚ
  coefficients []            i = 0ℚ
  coefficients ((q , k) ∷ l) i = I k i ℚ.* q ℚ.+ coefficients l i

  coefficients-value : ∀ l a → linearCombination w l a ≡ combine (coefficients l) a
  coefficients-value [] a = sym (trans (sym (*-distribˡ-sum 0ℚ (λ i → w i a))) (QP.*-zeroˡ (sum (λ i → w i a))))
  coefficients-value ((q , k) ∷ l) a = sym (begin
    sum (λ i → (I k i ℚ.* q ℚ.+ coefficients l i) ℚ.* w i a)
      ≡⟨ Q.sum-cong-≗ (λ i → QP.*-distribʳ-+ (w i a) (I k i ℚ.* q) (coefficients l i)) ⟩
    sum (λ i → (I k i ℚ.* q) ℚ.* w i a ℚ.+ coefficients l i ℚ.* w i a)
      ≡⟨ Q.∑-distrib-+ (λ i → (I k i ℚ.* q) ℚ.* w i a) (λ i → coefficients l i ℚ.* w i a) ⟩
    sum (λ i → (I k i ℚ.* q) ℚ.* w i a) ℚ.+ combine (coefficients l) a
      ≡⟨ cong₂ ℚ._+_ single (sym (coefficients-value l a)) ⟩
    q ℚ.* w k a ℚ.+ linearCombination w l a ∎)
    where
    open ≡-Reasoning
    single : sum (λ i → (I k i ℚ.* q) ℚ.* w i a) ≡ q ℚ.* w k a
    single = trans (Q.sum-cong-≗ (λ i → term-value (I k i) q (w i a)))
      (trans (sym (*-distribˡ-sum q (λ i → I k i ℚ.* w i a))) (cong (q ℚ.*_) (delta-left k (λ i → w i a))))

  coordinates : ∀ {f : A → ℚ} → Spanned w f → Fin N → ℚ
  coordinates (l , _) = coefficients l

  coordinates-value : ∀ {f : A → ℚ} (h : Spanned w f) a → f a ≡ combine (coordinates h) a
  coordinates-value (l , e) a = trans (e a) (coefficients-value l a)

  module _ (independent : Independent) where

    combine-injective : ∀ {p q : Fin N → ℚ} → (∀ a → combine p a ≡ combine q a) → ∀ i → p i ≡ q i
    combine-injective {p} {q} h i = trans (sym (cancel-difference (p i) (q i)))
      (trans (cong (ℚ._+ q i) (independent d vanishes i)) (QP.+-identityˡ (q i)))
      where
      open ≡-Reasoning
      d : Fin N → ℚ
      d j = p j ℚ.+ ℚ.- 1ℚ ℚ.* q j
      vanishes : ∀ a → combine d a ≡ 0ℚ
      vanishes a = begin
        combine d a
          ≡⟨ Q.sum-cong-≗ (λ j → distribute (p j) (q j) (w j a)) ⟩
        sum (λ j → p j ℚ.* w j a ℚ.+ ℚ.- 1ℚ ℚ.* (q j ℚ.* w j a))
          ≡⟨ Q.∑-distrib-+ (λ j → p j ℚ.* w j a) (λ j → ℚ.- 1ℚ ℚ.* (q j ℚ.* w j a)) ⟩
        combine p a ℚ.+ sum (λ j → ℚ.- 1ℚ ℚ.* (q j ℚ.* w j a))
          ≡⟨ cong₂ ℚ._+_ (h a) (sym (*-distribˡ-sum (ℚ.- 1ℚ) (λ j → q j ℚ.* w j a))) ⟩
        combine q a ℚ.+ ℚ.- 1ℚ ℚ.* combine q a
          ≡⟨ self-difference (combine q a) ⟩
        0ℚ ∎

    coordinates-unique : ∀ {f : A → ℚ} (h : Spanned w f) q → (∀ a → f a ≡ combine q a) → ∀ i → q i ≡ coordinates h i
    coordinates-unique h q e = combine-injective (λ a → trans (sym (e a)) (coordinates-value h a))

  ----------------------------------------------------------------------
  -- Matrices

  record Represents (M : Matrix N N) (φ : A → A) : Set where
    constructor represents
    field image : ∀ i a → w i (φ a) ≡ combine (M i) a

  open Represents

  represents-id : Represents I (λ a → a)
  represents-id = represents (λ i a → sym (delta-left i (λ j → w j a)))

  represents-∘ : ∀ {M M′ φ ψ} → Represents M φ → Represents M′ ψ → Represents (M · M′) (φ ∘ ψ)
  represents-∘ {M} {M′} {φ} {ψ} h h′ = represents λ i a → begin
    w i (φ (ψ a))
      ≡⟨ image h i (ψ a) ⟩
    sum (λ k → M i k ℚ.* w k (ψ a))
      ≡⟨ Q.sum-cong-≗ (λ k → trans (cong (M i k ℚ.*_) (image h′ k a)) (*-distribˡ-sum (M i k) (λ j → M′ k j ℚ.* w j a))) ⟩
    sum (λ k → sum (λ j → M i k ℚ.* (M′ k j ℚ.* w j a)))
      ≡⟨ ∑-comm (λ k j → M i k ℚ.* (M′ k j ℚ.* w j a)) ⟩
    sum (λ j → sum (λ k → M i k ℚ.* (M′ k j ℚ.* w j a)))
      ≡⟨ Q.sum-cong-≗ (λ j → trans (Q.sum-cong-≗ (λ k → sym (QP.*-assoc (M i k) (M′ k j) (w j a))))
           (sym (*-distribʳ-sum (w j a) (λ k → M i k ℚ.* M′ k j)))) ⟩
    combine ((M · M′) i) a ∎
    where open ≡-Reasoning

  represents-unique : Independent → ∀ {M M′ φ ψ} → Represents M φ → Represents M′ ψ →
    (∀ i a → w i (φ a) ≡ w i (ψ a)) → M ≋ M′
  represents-unique independent h h′ e i =
    combine-injective independent (λ a → trans (sym (image h i a)) (trans (e i a) (image h′ i a)))

-- Σ_i q_i w_i lies in the span of the w_i
sum-spanned : ∀ {A K : Set} (w : K → A → ℚ) {N : ℕ} (f : Fin N → A → ℚ) → (∀ i → Spanned w (f i)) →
  Spanned w (λ a → sum (λ i → f i a))
sum-spanned w {ℕ.zero}  f h = spanned-0 w
sum-spanned w {ℕ.suc N} f h = spanned-+ w (h zero) (sum-spanned w (f ∘ suc) (h ∘ suc))

combine-spanned : ∀ {A : Set} {N : ℕ} (w : Fin N → A → ℚ) q → Spanned w (combine w q)
combine-spanned w q = sum-spanned w (λ i a → q i ℚ.* w i a) (λ i → spanned-* w (q i) (spanned-term w i))
