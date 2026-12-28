{-# OPTIONS --safe --without-K #-}
-- A square matrix that is zero below the diagonal and has invertible diagonal entries has a left inverse.
--
-- Block form, with Δ = [d ρ; 0 Δ′] and L′Δ′ = I by induction:  L = [d⁻¹  −d⁻¹ρL′; 0  L′]  satisfies LΔ = I.
-- Used to turn a triangular nonvanishing matrix (Arithmetic.SingleColumnExtraction) into an identity block.
-- Constructive; the entries are built by recursion on the size, and the diagonal inverses are supplied by `inv`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.TriangularLeftInverse {c ℓ} (R : CommutativeRing c ℓ)
  (let module K = CommutativeRing R)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; suc; s≤s; z<s)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.Nat.Base using (s<s)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _≋_; _·_; I; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; sum-zero; delta-left; delta-right)

-- Zero below the diagonal, nonzero on it.
record Triangular {n} (Δ : Matrix n n) : Set (c ⊔ ℓ) where
  field
    below : ∀ {i j} → j < i → Δ i j ≈ 0#
    diag  : ∀ i → ¬ (Δ i i ≈ 0#)

private
  -- Σ_m (a·X m)·Z m = a·Σ_m X m·Z m.
  scale-out : ∀ {n} a (X Z : Fin n → Carrier) → sum {n} (λ m → (a * X m) * Z m) ≈ a * sum {n} (λ m → X m * Z m)
  scale-out {n} a X Z = trans (sum-cong-≋ {n} (λ m → *-assoc a (X m) (Z m)))
                              (sym (*-distribˡ-sum {n} a (λ m → X m * Z m)))

  -- Σ_m (Σ_p ρ p · L p m) · Δ m j = Σ_p ρ p · (L·Δ) p j.
  reassoc : ∀ {n} (ρ : Fin n → Carrier) (L Δ : Matrix n n) j →
            sum {n} (λ m → sum {n} (λ p → ρ p * L p m) * Δ m j) ≈ sum {n} (λ p → ρ p * (L · Δ) p j)
  reassoc {n} ρ L Δ j = begin
    sum {n} (λ m → sum {n} (λ p → ρ p * L p m) * Δ m j)
      ≈⟨ sum-cong-≋ {n} (λ m → *-distribʳ-sum {n} (Δ m j) (λ p → ρ p * L p m)) ⟩
    sum {n} (λ m → sum {n} (λ p → (ρ p * L p m) * Δ m j))
      ≈⟨ ∑-comm {n} {n} (λ m p → (ρ p * L p m) * Δ m j) ⟩
    sum {n} (λ p → sum {n} (λ m → (ρ p * L p m) * Δ m j))
      ≈⟨ sum-cong-≋ {n} (λ p → sum-cong-≋ {n} (λ m → *-assoc (ρ p) (L p m) (Δ m j))) ⟩
    sum {n} (λ p → sum {n} (λ m → ρ p * (L p m * Δ m j)))
      ≈⟨ sum-cong-≋ {n} (λ p → sym (*-distribˡ-sum {n} (ρ p) (λ m → L p m * Δ m j))) ⟩
    sum {n} (λ p → ρ p * (L · Δ) p j) ∎

  zero-sum : ∀ {n} (f g : Fin n → Carrier) → (∀ m → g m ≈ 0#) → sum {n} (λ m → f m * g m) ≈ 0#
  zero-sum {n} f g z = trans (sum-cong-≋ {n} (λ m → trans (*-cong refl (z m)) (zeroʳ (f m)))) (sum-zero n)

-- Left inverse by recursion on the size.
left-inverse : ∀ {n} (Δ : Matrix n n) → Triangular Δ → Σ (Matrix n n) λ L → L · Δ ≋ I
left-inverse {ℕ.zero} Δ T = (λ ()) , (λ ())
left-inverse {suc n} Δ T with inv (Triangular.diag T zero) | left-inverse (λ i j → Δ (suc i) (suc j))
  (record { below = λ lt → Triangular.below T (s<s lt) ; diag = λ i → Triangular.diag T (suc i) })
... | y , dy | L′ , L′Δ′ = L , prf
  where
    ρ : Fin n → Carrier
    ρ j = Δ zero (suc j)
    Δ′ : Matrix n n
    Δ′ i j = Δ (suc i) (suc j)
    L : Matrix (suc n) (suc n)
    L zero zero = y
    L zero (suc j) = (- y) * sum {n} (λ p → ρ p * L′ p j)
    L (suc i) zero = 0#
    L (suc i) (suc j) = L′ i j

    col0 : ∀ m → Δ (suc m) zero ≈ 0#
    col0 m = Triangular.below T z<s

    prf : L · Δ ≋ I
    prf zero zero = begin
      y * Δ zero zero + sum {n} (λ m → L zero (suc m) * Δ (suc m) zero)
        ≈⟨ +-cong (trans (*-comm _ _) dy) (zero-sum {n} (λ m → L zero (suc m)) (λ m → Δ (suc m) zero) col0) ⟩
      1# + 0# ≈⟨ +-identityʳ _ ⟩
      1# ∎
    prf zero (suc j) = begin
      y * ρ j + sum {n} (λ m → ((- y) * sum {n} (λ p → ρ p * L′ p m)) * Δ′ m j)
        ≈⟨ +-cong refl (scale-out (- y) (λ m → sum {n} (λ p → ρ p * L′ p m)) (λ m → Δ′ m j)) ⟩
      y * ρ j + (- y) * sum {n} (λ m → sum {n} (λ p → ρ p * L′ p m) * Δ′ m j)
        ≈⟨ +-cong refl (*-cong refl (reassoc ρ L′ Δ′ j)) ⟩
      y * ρ j + (- y) * sum {n} (λ p → ρ p * (L′ · Δ′) p j)
        ≈⟨ +-cong refl (*-cong refl (sum-cong-≋ {n} (λ p → *-cong refl (L′Δ′ p j)))) ⟩
      y * ρ j + (- y) * sum {n} (λ p → ρ p * I p j)
        ≈⟨ +-cong refl (*-cong refl (delta-right j ρ)) ⟩
      y * ρ j + (- y) * ρ j ≈⟨ sym (distribʳ (ρ j) y (- y)) ⟩
      (y + (- y)) * ρ j ≈⟨ trans (*-cong (-‿inverseʳ y) refl) (zeroˡ (ρ j)) ⟩
      0# ∎
    prf (suc i) zero = begin
      0# * Δ zero zero + sum {n} (λ m → L′ i m * Δ (suc m) zero)
        ≈⟨ +-cong (zeroˡ _) (zero-sum {n} (λ m → L′ i m) (λ m → Δ (suc m) zero) col0) ⟩
      0# + 0# ≈⟨ +-identityʳ _ ⟩
      0# ∎
    prf (suc i) (suc j) = begin
      0# * ρ j + sum {n} (λ m → L′ i m * Δ′ m j) ≈⟨ +-cong (zeroˡ _) refl ⟩
      0# + sum {n} (λ m → L′ i m * Δ′ m j) ≈⟨ +-identityˡ _ ⟩
      (L′ · Δ′) i j ≈⟨ L′Δ′ i j ⟩
      I i j ∎
