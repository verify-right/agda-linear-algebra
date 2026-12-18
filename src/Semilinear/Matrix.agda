{-# OPTIONS --safe --without-K #-}
-- σ-semilinear maps in matrix form. For a ring endomorphism σ of a
-- commutative ring R and A : Matrix m n, the map
--   F_A(x) = A · σ(x)          (σ applied entrywise)
-- is σ-semilinear. Results:
--   * F_A ∘ F_B = F_{A·σ(B)} ∘ σ, i.e. F_A(F_B x) = (A·σB)·σ²x   (`compose`);
--   * Fⁿ_A(x) = Aₙ · σⁿ(x), Aₙ = A·σ(A)·…·σⁿ⁻¹(A)               (`iterate`);
--   * twisted basis change: B′ · F_A(B·y) = F_{A′}(y) with A′ = B′·A·σ(B)
--     (`change`); when B′·B = I this is F_A in the coordinates x = B y;
--   * det σ(A) = σ(det A), det A′ = det B′ · det A · σ(det B),
--     det Aₙ = det A · σ(det A) · … · σⁿ⁻¹(det A)                (`det-change`, `det-iterate`).
-- Reference: N. Bourbaki, Algebra I, Ch. II, §1.13 (semilinear maps);
--   for the iteration and change-of-basis rules of σ-linear operators (F-isocrystals):
--   J.-M. Fontaine and Y. Ouyang, Theory of p-adic Galois Representations, §8.1.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Semilinear.Matrix {c ℓ} (R : CommutativeRing c ℓ)
  (σ : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing R) σ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open CommutativeRing R
open IsRingHomomorphism hom using (+-homo; *-homo; 1#-homo; 0#-homo) renaming (⟦⟧-cong to σ-cong)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; sum; sum-cong-≋)
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.Determinant.Hom R R σ hom using (sum-hom; det-hom)

private
  variable m n k p : ℕ

-- σ applied entrywise.
σM : Matrix m n → Matrix m n
σM A i j = σ (A i j)

σM-cong : {A B : Matrix m n} → A ≋ B → σM A ≋ σM B
σM-cong e i j = σ-cong (e i j)

σM-· : (A : Matrix m k) (B : Matrix k n) → σM (A · B) ≋ σM A · σM B
σM-· A B i j = trans (sum-hom (λ l → A i l * B l j)) (sum-cong-≋ λ l → *-homo (A i l) (B l j))

σM-I : σM (I {n}) ≋ I
σM-I {suc n} Fin.zero Fin.zero = 1#-homo
σM-I {suc n} Fin.zero (Fin.suc j) = 0#-homo
σM-I {suc n} (Fin.suc i) Fin.zero = 0#-homo
σM-I {suc n} (Fin.suc i) (Fin.suc j) = σM-I {n} i j

-- The semilinear map of A, on columns (or any number p of columns).
apply : Matrix m n → Matrix n p → Matrix m p
apply A x = A · σM x

apply-cong : (A : Matrix m n) {x y : Matrix n p} → x ≋ y → apply A x ≋ apply A y
apply-cong A e = ·-cong (≋-refl {A = A}) (σM-cong e)

-- σⁿ, entrywise.
σⁿ : ℕ → Matrix m n → Matrix m n
σⁿ zero x = x
σⁿ (suc t) x = σM (σⁿ t x)

compose : (A : Matrix m n) (B : Matrix n k) (x : Matrix k p) →
  apply A (apply B x) ≋ (A · σM B) · σⁿ 2 x
compose A B x = ≋-trans (·-cong (≋-refl {A = A}) (σM-· B (σM x))) (≋-sym (·-assoc A (σM B) (σM (σM x))))

------------------------------------------------------------------------
-- Iteration.

-- Aₙ = A · σ(Aₙ₋₁), A₀ = I.
pow : Matrix n n → ℕ → Matrix n n
pow A zero = I
pow A (suc t) = A · σM (pow A t)

iterateF : Matrix n n → ℕ → Matrix n p → Matrix n p
iterateF A zero x = x
iterateF A (suc t) x = apply A (iterateF A t x)

iterate : (A : Matrix n n) (t : ℕ) (x : Matrix n p) → iterateF A t x ≋ pow A t · σⁿ t x
iterate A zero x = ≋-sym (·-identityˡ x)
iterate A (suc t) x = ≋-trans (apply-cong A (iterate A t x))
  (≋-trans (·-cong (≋-refl {A = A}) (σM-· (pow A t) (σⁿ t x)))
    (≋-sym (·-assoc A (σM (pow A t)) (σM (σⁿ t x)))))

------------------------------------------------------------------------
-- Twisted change of basis.

change : (A B B′ : Matrix n n) (y : Matrix n p) →
  B′ · apply A (B · y) ≋ (B′ · A · σM B) · σM y
change A B B′ y = ≋-trans (·-cong (≋-refl {A = B′}) (≋-trans (·-cong (≋-refl {A = A}) (σM-· B y)) (≋-sym (·-assoc A (σM B) (σM y)))))
  (≋-trans (≋-sym (·-assoc B′ (A · σM B) (σM y))) (·-cong (≋-sym (·-assoc B′ A (σM B))) (≋-refl {A = σM y})))

------------------------------------------------------------------------
-- Determinants.

det-σ : (A : Matrix n n) → det (σM A) ≈ σ (det A)
det-σ A = sym (det-hom A)

det-change : (A B B′ : Matrix n n) → det (B′ · A · σM B) ≈ det B′ * det A * σ (det B)
det-change A B B′ = trans (det-mul (B′ · A) (σM B)) (*-cong (det-mul B′ A) (det-σ B))

-- det A · σ(det A) · … · σⁿ⁻¹(det A).
norm : Carrier → ℕ → Carrier
norm a zero = 1#
norm a (suc t) = a * σ (norm a t)

det-iterate : (A : Matrix n n) (t : ℕ) → det (pow A t) ≈ norm (det A) t
det-iterate {n} A zero = det-identity n
det-iterate A (suc t) = trans (det-mul A (σM (pow A t)))
  (*-congˡ (trans (det-σ (pow A t)) (σ-cong (det-iterate A t))))
