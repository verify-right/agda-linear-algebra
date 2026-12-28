{-# OPTIONS --safe --without-K #-}
-- Hadamard-type height bound for the integer Vandermonde matrix at supplied scalars.
--
-- For an integer square matrix A with entries ∣A i k∣ ≤ B, Hadamard's inequality (`Matrix.IntegerHadamard.hadamard-ℤ`)
-- gives det(A)² ≤ ∏ᵢ ‖rowᵢ‖², and ‖rowᵢ‖² ≤ d·B². Hence det(A)² ≤ (d·B²)^d (`det-square-bound`).
-- For the moment-curve rows at scalars with ∣s i∣ ≤ m, B = (max 1 m)^{d−1} (`Arithmetic.RationalScalarSupply.moment-bound-max`).
-- Scope: the determinant only. A bound for the inverse (adjugate entries are (d−1)×(d−1) minors) is not proved here;
-- `Arithmetic.VandermondeInverse` gives the inverse by explicit interpolation coefficients, with no height estimate.
module Arithmetic.IntegerVandermondeHeight where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _*_;  _^_; _⊔_; z≤n)
open import Data.Nat.Properties as NP using (*-mono-≤; ≤-trans; ≤-refl; ≤-reflexive)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣) renaming (_≤_ to _≤ℤ_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Arithmetic.IntegerRational using (ordered; square-nonneg)
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; Row)
import Matrix.Hadamard ℤP.+-*-commutativeRing ordered square-nonneg as HZ
open import Matrix.IntegerHadamard using (hadamard-ℤ)
open import Arithmetic.RationalScalarSupply using (moment; moment-bound-max)
open import Arithmetic.ColumnFlushRat using (σ)

-- Entrywise bound B on a row of length k: the squared norm is at most k·B².
row-norm-bound : ∀ {k} (r : Row k) B → (∀ l → ∣ r l ∣ ≤ B) → ∣ HZ.dot r r ∣ ≤ k * (B * B)
row-norm-bound {zero} r B h = z≤n
row-norm-bound {suc k} r B h = ≤-trans (ℤP.∣i+j∣≤∣i∣+∣j∣ (r Data.Fin.Base.zero ℤ.* r Data.Fin.Base.zero) _)
  (NP.+-mono-≤ (≤-trans (≤-reflexive (ℤP.abs-* (r Data.Fin.Base.zero) (r Data.Fin.Base.zero))) (*-mono-≤ (h Data.Fin.Base.zero) (h Data.Fin.Base.zero)))
               (row-norm-bound (λ l → r (Data.Fin.Base.suc l)) B (λ l → h (Data.Fin.Base.suc l))))

-- Product of the squared row norms.
norms-bound : ∀ {k d} (A : Fin d → Row k) B → (∀ i l → ∣ A i l ∣ ≤ B) → ∣ HZ.norms (tabulate A) ∣ ≤ (k * (B * B)) ^ d
norms-bound {k} {zero} A B h = ≤-refl
norms-bound {k} {suc d} A B h = ≤-trans (≤-reflexive (ℤP.abs-* (HZ.dot (A Data.Fin.Base.zero) (A Data.Fin.Base.zero)) _))
  (*-mono-≤ (row-norm-bound (A Data.Fin.Base.zero) B (h Data.Fin.Base.zero)) (norms-bound (λ i → A (Data.Fin.Base.suc i)) B (λ i → h (Data.Fin.Base.suc i))))

private
  ≤-abs : ∀ b → b ≤ℤ + ∣ b ∣
  ≤-abs (+ n) = ℤ.+≤+ ≤-refl
  ≤-abs ℤ.-[1+ n ] = ℤ.-≤+

  ≤-abs-mono : ∀ a b → ℤ.0ℤ ≤ℤ a → a ≤ℤ b → ∣ a ∣ ≤ ∣ b ∣
  ≤-abs-mono a b 0≤a a≤b = ℤP.drop‿+≤+ (ℤP.≤-trans (ℤP.≤-reflexive (ℤP.0≤i⇒+∣i∣≡i 0≤a)) (ℤP.≤-trans a≤b (≤-abs b)))

-- det(A)² ≤ (d·B²)^d.
det-square-bound : ∀ {d} (A : Fin d → Row d) B → (∀ i l → ∣ A i l ∣ ≤ B) → ∣ det A ∣ * ∣ det A ∣ ≤ (d * (B * B)) ^ d
det-square-bound {d} A B h = ≤-trans (≤-reflexive (sym (ℤP.abs-* (det A) (det A))))
  (≤-trans (≤-abs-mono (det A ℤ.* det A) (HZ.norms (tabulate A)) (square-nonneg (det A)) (hadamard-ℤ A)) (norms-bound A B h))

-- Moment-curve rows at scalars s i with ∣s i∣ ≤ m.
vandermonde : ∀ d → (Fin d → ℤ) → Fin d → Row d
vandermonde d s i = moment d (s i)

-- For d scalars of absolute value ≤ m: det(V)² ≤ (d·((max 1 m)^{d−1})²)^d.
vandermonde-det-bound : ∀ d m (i : Fin d → Fin (suc m)) →
  ∣ det (vandermonde d (λ r → σ m (i r))) ∣ * ∣ det (vandermonde d (λ r → σ m (i r))) ∣
    ≤ (d * (((1 ⊔ m) ^ ℕ.pred d) * ((1 ⊔ m) ^ ℕ.pred d))) ^ d
vandermonde-det-bound d m i = det-square-bound (vandermonde d (λ r → σ m (i r))) ((1 ⊔ m) ^ ℕ.pred d)
  (λ r l → moment-bound-max d m (i r) l)
