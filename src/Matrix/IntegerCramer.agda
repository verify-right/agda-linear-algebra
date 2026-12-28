{-# OPTIONS --safe --without-K #-}
-- Cramer's rule over ℤ with explicit height bounds.
--
-- Problem.  Let S be an integer n×n matrix with d = det S ≠ 0 and v an integer row.  The row
-- α = v·S⁻¹ is rational, with common denominator d and numerators
--     Nᵢ = D(S with row i replaced by v)      (`numerator`).
-- A cost that depends on the height of α (see `Tensor.CramerTransfer`) needs bounds on d and Nᵢ.
--
-- Results.
--   `cramer-identity`   d · v_c = Σᵢ Nᵢ · S_{ic}              (v = Σᵢ (Nᵢ/d) · Sᵢ, no division).
--   `numerator-bound`   Nᵢ² ≤ K^n,   K = n·H²,   when |S_{ij}| ≤ H and |v_j| ≤ H.
--   `denominator-bound` d²  ≤ K^n.
--   `cramer-height`     |Nᵢ| ≤ a and |d| ≤ a whenever K^n ≤ a².
-- The constants are those of Hadamard's inequality (`Matrix.IntegerBounds`), which is stronger than
-- the Leibniz bound |det| ≤ n!·H^n obtained from the permutation expansion.  The bounds use
-- `Arithmetic.HeightCalculus.Bound`.
-- Proof of `cramer-identity`: Nᵢ = Σⱼ v_j · adj S j i by linearity of D in row i
-- (`Matrix.Adjugate.row-linear`), then adj S · S = d·I (`Matrix.GramProjector.left-adjugate`,
-- which needs d cancellable in ℤ).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter XIII, §4, Proposition 4.16;
--   J. Hadamard, Bull. Sci. Math. 17 (1893), 240–248 for the determinant bound.
module Matrix.IntegerCramer where

open import Data.Nat.Base as ℕ using (ℕ; _^_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣; NonZero)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (lookup; tabulate; _[_]≔_)
open import Data.Vec.Properties using (lookup∘update; lookup∘update′; lookup∘tabulate)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Determinant ℤP.+-*-commutativeRing using (D; det; Row)
open import Matrix.Adjugate ℤP.+-*-commutativeRing using (adj; row-linear)
open import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) using
  (Matrix; _≋_; _·_; I; sum; sum-cong-≋; ≋-refl; ≋-trans; ≋-sym; ·-assoc; ·-cong; ·-identityʳ)
open import Matrix.GramProjector ℤP.+-*-commutativeRing using (_⋆_; left-adjugate; ⋆-cong; ·-⋆ˡ)
open import Matrix.IntegerBounds using (D-bound; det-bound; sq-bound)
open import Arithmetic.HeightCalculus using (Bound)

private variable n : ℕ

-- Numerator of the i-th coefficient of v in the rows of S.
numerator : (S : Matrix n n) (v : Row n) (i : Fin n) → ℤ
numerator S v i = D (tabulate S [ i ]≔ v)

-- The determinant is cancellable in ℤ when nonzero.
cancel-det : (S : Matrix n n) → NonZero (det S) → ∀ {x y} → det S ℤ.* x ≡ det S ℤ.* y → x ≡ y
cancel-det S nz {x} {y} = ℤP.*-cancelˡ-≡ (det S) x y ⦃ nz ⦄

-- d · v_c = Σᵢ Nᵢ · S_{ic}.
cramer-identity : (S : Matrix n n) → NonZero (det S) → (v : Row n) (c : Fin n) →
  det S ℤ.* v c ≡ sum {n} (λ i → numerator S v i ℤ.* S i c)
cramer-identity {n} S nz v c = P.sym (P.trans (sum-cong-≋ {n} (λ i → P.cong (ℤ._* S i c) (row-linear (tabulate S) i v))) chain₀)
  where
  V : Matrix 1 n
  V _ j = v j
  chain : ((V · adj S) · S) ≋ det S ⋆ V
  step₁ : (V · (adj S · S)) ≋ (V · (det S ⋆ I))
  step₁ = ·-cong {A = V} {A′ = V} {B = adj S · S} {B′ = det S ⋆ I} ≋-refl (left-adjugate S (cancel-det S nz))
  step₂ : (V · (det S ⋆ I)) ≋ det S ⋆ V
  step₂ = ≋-trans (·-⋆ˡ (det S) V I) (⋆-cong {s = det S} P.refl (·-identityʳ V))
  chain = ≋-trans (·-assoc V (adj S) S) (≋-trans step₁ step₂)
  chain₀ : sum {n} (λ i → sum {n} (λ j → v j ℤ.* adj S j i) ℤ.* S i c) ≡ det S ℤ.* v c
  chain₀ = chain Data.Fin.Base.zero c

-- A row of entries bounded by H, put in place of row i of an H-bounded matrix.
replace-bound : (S : Matrix n n) (v : Row n) {H : ℕ} → (∀ i j → ∣ S i j ∣ ℕ.≤ H) → (∀ j → ∣ v j ∣ ℕ.≤ H) →
  ∀ i m l → ∣ lookup (tabulate S [ i ]≔ v) m l ∣ ℕ.≤ H
replace-bound S v {H} bs bv i m l with m FP.≟ i
... | yes P.refl = P.subst (λ x → ∣ x l ∣ ℕ.≤ H) (P.sym (lookup∘update m (tabulate S) v)) (bv l)
... | no m≢i = P.subst (λ x → ∣ x l ∣ ℕ.≤ H)
  (P.sym (P.trans (lookup∘update′ m≢i (tabulate S) v) (lookup∘tabulate S m))) (bs m l)

-- Nᵢ² ≤ K^n with K = n·H².
numerator-bound : (S : Matrix n n) (v : Row n) {H : ℕ} → (∀ i j → ∣ S i j ∣ ℕ.≤ H) → (∀ j → ∣ v j ∣ ℕ.≤ H) → ∀ i →
  numerator S v i ℤ.* numerator S v i ℤ.≤ + ((n ℕ.* (H ℕ.* H)) ^ n)
numerator-bound S v bs bv i = D-bound (tabulate S [ i ]≔ v) (replace-bound S v bs bv i)

-- d² ≤ K^n.
denominator-bound : (S : Matrix n n) {H : ℕ} → (∀ i j → ∣ S i j ∣ ℕ.≤ H) →
  det S ℤ.* det S ℤ.≤ + ((n ℕ.* (H ℕ.* H)) ^ n)
denominator-bound = λ S bs → det-bound S bs

-- Height form: if K^n ≤ a² then the common denominator and all numerators have height ≤ a.
cramer-height : (S : Matrix n n) (v : Row n) {H a : ℕ} → (∀ i j → ∣ S i j ∣ ℕ.≤ H) → (∀ j → ∣ v j ∣ ℕ.≤ H) →
  (n ℕ.* (H ℕ.* H)) ^ n ℕ.≤ a ℕ.* a →
  Bound a (det S) × (∀ i → Bound a (numerator S v i))
cramer-height S v bs bv le =
  sq-bound (det S) (denominator-bound S bs) le , λ i → sq-bound (numerator S v i) (numerator-bound S v bs bv i) le
