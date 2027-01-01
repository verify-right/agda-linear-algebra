{-# OPTIONS --safe --without-K #-}
-- Sums over coefficient vectors, from a finite sum over the coefficient set.
--
-- `FiniteSum R` is the interface of a sum Σ_{x∈R} F(x) ∈ ℤ over a finite set R:
-- congruence, interchange of two sums, invariance under a bijection of R, and
-- taking out an integer factor. A listing of R without repetitions provides it.
-- `vecΣ n F` = Σ_{v : Vec R n} F(v) is the iterated sum, head coordinate
-- outermost. It has no proof fields; the laws are:
--   * `vecΣ-cong`, `vecΣ-scale` (linearity), `vecΣ-zero`;
--   * `vecΣ-swap`: the sums over two blocks of coordinates commute;
--   * `vecΣ-split`: Σ over Vec (d + k) = Σ over the first d and the last k coordinates;
--   * `vecΣ-bij`: invariance under a coordinatewise bijection v ↦ (τ_j v_j),
--     where the bijection at coordinate j may depend on a state that evolves
--     along the vector (scaling by a unit, translation by a fixed vector).
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Vec.Base as V using (Vec; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)
module Algebra.VectorSum where

record FiniteSum (R : Set) : Set where
  field
    Σ : (R → ℤ) → ℤ
    Σ-cong : ∀ {F G : R → ℤ} → (∀ x → F x ≡ G x) → Σ F ≡ Σ G
    Σ-swap : ∀ (F : R → R → ℤ) → Σ (λ a → Σ (λ b → F a b)) ≡ Σ (λ b → Σ (λ a → F a b))
    Σ-bij : ∀ (e e′ : R → R) → (∀ x → e′ (e x) ≡ x) → (∀ x → e (e′ x) ≡ x) →
      ∀ (F : R → ℤ) → Σ (λ x → F (e x)) ≡ Σ F
    Σ-scale : ∀ k (F : R → ℤ) → Σ (λ x → k ℤ.* F x) ≡ k ℤ.* Σ F

module _ {R : Set} (FS : FiniteSum R) where
  open FiniteSum FS

  vecΣ : ∀ n → (Vec R n → ℤ) → ℤ
  vecΣ zero F = F []
  vecΣ (suc n) F = Σ (λ a → vecΣ n (λ v → F (a ∷ v)))

  vecΣ-cong : ∀ n {F G : Vec R n → ℤ} → (∀ v → F v ≡ G v) → vecΣ n F ≡ vecΣ n G
  vecΣ-cong zero e = e []
  vecΣ-cong (suc n) e = Σ-cong (λ a → vecΣ-cong n (λ v → e (a ∷ v)))

  vecΣ-scale : ∀ n k (F : Vec R n → ℤ) → vecΣ n (λ v → k ℤ.* F v) ≡ k ℤ.* vecΣ n F
  vecΣ-scale zero k F = refl
  vecΣ-scale (suc n) k F = trans (Σ-cong (λ a → vecΣ-scale n k (λ v → F (a ∷ v)))) (Σ-scale k _)

  vecΣ-zero : ∀ n → vecΣ n (λ _ → ℤ.+ 0) ≡ ℤ.+ 0
  vecΣ-zero n = trans (vecΣ-cong n (λ _ → refl)) (trans (vecΣ-scale n (ℤ.+ 0) (λ _ → ℤ.+ 0)) refl)

  -- A sum over R commutes with a sum over vectors.
  Σ-vecΣ-swap : ∀ n (X : R → Vec R n → ℤ) → Σ (λ a → vecΣ n (X a)) ≡ vecΣ n (λ v → Σ (λ a → X a v))
  Σ-vecΣ-swap zero X = refl
  Σ-vecΣ-swap (suc n) X = trans (Σ-swap (λ a b → vecΣ n (λ v → X a (b ∷ v))))
    (Σ-cong (λ b → Σ-vecΣ-swap n (λ a v → X a (b ∷ v))))

  vecΣ-swap : ∀ d k (F : Vec R d → Vec R k → ℤ) →
    vecΣ d (λ l → vecΣ k (F l)) ≡ vecΣ k (λ h → vecΣ d (λ l → F l h))
  vecΣ-swap zero k F = refl
  vecΣ-swap (suc d) k F = trans (Σ-cong (λ a → vecΣ-swap d k (λ l h → F (a ∷ l) h)))
    (Σ-vecΣ-swap k (λ a h → vecΣ d (λ l → F (a ∷ l) h)))

  vecΣ-split : ∀ d k (H : Vec R (d ℕ.+ k) → ℤ) →
    vecΣ (d ℕ.+ k) H ≡ vecΣ d (λ l → vecΣ k (λ h → H (l ++ h)))
  vecΣ-split zero k H = refl
  vecΣ-split (suc d) k H = Σ-cong (λ a → vecΣ-split d k (λ v → H (a ∷ v)))

  -- Apply τ s to the head and evolve the state along the vector.
  mapτ : ∀ {S : Set} (τ : S → R → R) (next : S → S) {n} → S → Vec R n → Vec R n
  mapτ τ next s [] = []
  mapτ τ next s (a ∷ v) = τ s a ∷ mapτ τ next (next s) v

  -- Invariance under a coordinatewise bijection with evolving state.
  vecΣ-bij : ∀ {S : Set} (τ τ′ : S → R → R) (next : S → S)
    (τ′τ : ∀ s x → τ′ s (τ s x) ≡ x) (ττ′ : ∀ s x → τ s (τ′ s x) ≡ x) →
    ∀ n s (F : Vec R n → ℤ) → vecΣ n (λ v → F (mapτ τ next s v)) ≡ vecΣ n F
  vecΣ-bij τ τ′ next τ′τ ττ′ zero s F = refl
  vecΣ-bij τ τ′ next τ′τ ττ′ (suc n) s F =
    trans (Σ-cong (λ a → vecΣ-bij τ τ′ next τ′τ ττ′ n (next s) (λ v → F (τ s a ∷ v))))
      (Σ-bij (τ s) (τ′ s) (τ′τ s) (ττ′ s) (λ a → vecΣ n (λ v → F (a ∷ v))))
