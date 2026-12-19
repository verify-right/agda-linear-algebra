{-# OPTIONS --safe --without-K #-}
-- Two-sided matrix equations as one-sided linear systems (the "vec trick").
--
-- Roth's column lemma `Matrix.KroneckerVec.kronecker-mulVec-vec` says (B ⊗ A)·vec X = vec (A·X·Bᵀ). Vectorization is
-- a bijection (`unvec-vec`, `vec-unvec`), so it carries the equation and its solution set across:
--     equation⇔      A·X·Bᵀ ≋ C                    ⇔   (B ⊗ A)·vec X ≐ vec C
--     solvable⇔      ∃X, A·X·Bᵀ ≋ C                ⇔   ∃v, (B ⊗ A)·v ≐ vec C
-- The right-hand side is a membership question for the row space of one matrix, which is what the integer and field
-- solvers decide. This is Posur's Theorem 6.9 in the concrete case of module presentations over a commutative
-- semiring, where the homomorphism structure is the Kronecker product (his Example 6.5); the trick itself is older,
-- from Zerz–Lomadze (2002) and Barakat–Robertz (2008).
--
-- Together with `Freyd.LinearSystem` this is the whole reduction for one equation: an equation between maps of
-- presentations becomes a matrix equation with the witness and the slack as unknowns, and each matrix equation with
-- its unknown in the middle becomes a one-sided system here. The transpose is only a convention: pass Bᵀ when the
-- equation is written with the right factor untransposed.
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.VecSystem {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; trans; sym; refl; reflexive; *-cong; *-comm; setoid)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔)
open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix; _·_; _≋_; ≋-sym; ≋-trans; _ᵀ; sum-cong-≋)
open import Matrix.Kronecker R using (_⊗_)
open import Matrix.KroneckerVec R using (Vector; _≐_; mulVec; vec; unvec; vec-entry; unvec-vec; vec-unvec; by-pairs-vec; kronecker-mulVec-vec)

-- Transpose of a product (not in `Matrix.Base`): over a commutative semiring the entries only need `*-comm`.
·-transpose : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) → ((A · B) ᵀ) ≋ ((B ᵀ) · (A ᵀ))
·-transpose {n = n} A B i j = sum-cong-≋ {n} (λ k → *-comm (A j k) (B k i))

-- Vectorization as a one-row matrix, so that the trick can be used with the row-space tooling (`Through`,
-- `Freyd.RowIntersection`), which multiplies on the left by a matrix of coefficients.

vecR : ∀ {m n} → Matrix m n → Matrix 1 (n ℕ.* m)
vecR X _ = vec X

-- Right multiplication by the transpose of the Kronecker matrix is the two-sided product, in row form.
kron-row : ∀ {l m n p} (A : Matrix l m) (X : Matrix m n) (B : Matrix p n) →
  (vecR X · ((B ⊗ A) ᵀ)) ≋ vecR (A · X · B ᵀ)
kron-row {l} {m} {n} {p} A X B i j = trans
  (sum-cong-≋ (λ k → *-comm (vec X k) ((B ⊗ A) j k)))
  (kronecker-mulVec-vec A X B j)

-- Vectorization reflects and preserves entrywise equality.
vec-cong : ∀ {m n} {X Y : Matrix m n} → X ≋ Y → vec X ≐ vec Y
vec-cong {m} {n} {X} {Y} e = by-pairs-vec {n} {m} λ j i →
  trans (reflexive (vec-entry X i j))
    (trans (e i j) (sym (reflexive (vec-entry Y i j))))

vec-reflects : ∀ {m n} {X Y : Matrix m n} → vec X ≐ vec Y → X ≋ Y
vec-reflects {m} {n} {X} {Y} e i j =
  trans (sym (reflexive (vec-entry X i j)))
    (trans (e _) (reflexive (vec-entry Y i j)))

module _ {l m n p} (A : Matrix l m) (B : Matrix p n) (C : Matrix l p) where

  private
    mulVec-cong : ∀ {u w : Vector (n ℕ.* m)} → u ≐ w → mulVec (B ⊗ A) u ≐ mulVec (B ⊗ A) w
    mulVec-cong h i = sum-cong-≋ (λ k → *-cong refl (h k))

  -- One equation, one unknown.
  to-system : ∀ (X : Matrix m n) → (A · X · B ᵀ) ≋ C → mulVec (B ⊗ A) (vec X) ≐ vec C
  to-system X e i = trans (kronecker-mulVec-vec A X B i) (vec-cong e i)

  from-system : ∀ (X : Matrix m n) → mulVec (B ⊗ A) (vec X) ≐ vec C → (A · X · B ᵀ) ≋ C
  from-system X e = vec-reflects (λ i → trans (sym (kronecker-mulVec-vec A X B i)) (e i))

  equation⇔ : ∀ (X : Matrix m n) → ((A · X · B ᵀ) ≋ C) ⇔ (mulVec (B ⊗ A) (vec X) ≐ vec C)
  equation⇔ X = mk⇔ (to-system X) (from-system X)

  -- Solution sets: a two-sided equation is solvable exactly when the Kronecker system is.
  solvable⇔ : (Σ (Matrix m n) λ X → (A · X · B ᵀ) ≋ C) ⇔ (Σ (Vector (n ℕ.* m)) λ v → mulVec (B ⊗ A) v ≐ vec C)
  solvable⇔ = mk⇔ forward backward
    where
    forward : (Σ (Matrix m n) λ X → (A · X · B ᵀ) ≋ C) → Σ (Vector (n ℕ.* m)) λ v → mulVec (B ⊗ A) v ≐ vec C
    forward (X , e) = vec X , to-system X e
    backward : (Σ (Vector (n ℕ.* m)) λ v → mulVec (B ⊗ A) v ≐ vec C) → Σ (Matrix m n) λ X → (A · X · B ᵀ) ≋ C
    backward (v , e) = unvec {m} {n} v , from-system (unvec {m} {n} v) (λ i → trans (mulVec-cong (vec-unvec {m} {n} v) i) (e i))
