{-# OPTIONS --safe --without-K #-}
-- Torsion of the cokernel of a diagonal (Smith) integer matrix, in pivot coordinates.
--
-- Let D = diag(d₁,…,d_r,0,…,0) be a `Smith` matrix with pivots dᵢ > 0. A column x ∈ ℤᵐ is
-- torsion modulo im D when k·x ∈ im D for some k ≥ 1. Then
--
--   x is torsion   ⇔   x = D·y + residue b   for some y and some b : Fin (d₁⋯d_r),
--   residue b = D·y + residue b′  ⇒  b ≡ b′ (and the same for b′ ↔ b).
--
-- Here `residue b` has the i-th pivot coordinate in {0,…,dᵢ-1} (the mixed-radix digits of b)
-- and every other coordinate 0. So the torsion subgroup of coker D has exactly
-- `index s = d₁⋯d_r` elements, listed without repetition by `residue`.
-- No divisibility dᵢ ∣ dᵢ₊₁ is used. Reference: the structure theorem for finitely generated
-- modules over a PID, e.g. Lang, Algebra, XV Thm 2.1 (diagonal case).
module Arithmetic.SmithTorsionDiagonal where

open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Corner Z.+-*-commutativeRing using (corner)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot)
open import Arithmetic.MatrixImage (+ 0) using (module Column; module Block)
open Column using (cons; tail; expand)
open import Arithmetic.Saturation using (scale; linear)
open import Arithmetic.MatrixIndex using (_⊞_; add; index)
open import Arithmetic.ScalarImage using (rep; module Residue)

-- k+1 times x lies in the image of A.
Torsion : ∀ {m n} → Matrix m n → Matrix m 1 → Set
Torsion {n = n} A x = ∃ λ k → ∃ λ (y : Matrix n 1) → A · y ≋ scale (+ suc k) x

-- The canonical torsion representatives, indexed by mixed-radix digits.
residue : ∀ {m n} {D : Matrix m n} (s : Smith D) → Fin (index s) → Matrix m 1
residue (no-rows _) _ = λ ()
residue (no-cols _) _ = O
residue (zeros _ _) _ = O
residue (pivot d D e dv s) b =
  cons (rep (proj₁ (remQuot {suc d} (index s) b))) (residue s (proj₂ (remQuot {suc d} (index s) b)))

private
  residue-combine : ∀ {m n d} {A : Matrix (suc m) (suc n)} {D : Matrix m n} (e : A ≋ corner (+ suc d) D) dv
    (s : Smith D) a c →
    residue (pivot d D e dv s) (combine a c) ≋ cons (rep a) (residue s c)
  residue-combine e dv s a c i j =
    cong (λ p → cons (rep (proj₁ p)) (residue s (proj₂ p)) i j) (remQuot-combine a c)

  inject : ∀ {h r} (b b′ : Fin (h N.* r)) →
    proj₁ (remQuot {h} r b) ≡ proj₁ (remQuot {h} r b′) →
    proj₂ (remQuot {h} r b) ≡ proj₂ (remQuot {h} r b′) → b ≡ b′
  inject {h} {r} b b′ p q = trans (sym (combine-remQuot {h} r b))
    (trans (cong₂ combine p q) (combine-remQuot {h} r b′))

  -- A matrix with no columns, or only zeros, has no torsion outside the zero column.
  null-torsion : ∀ {m n} (D : Matrix m n) (x : Matrix m 1) →
    (∀ (y : Matrix n 1) → D · y ≋ O) → Torsion D x → x ≋ O
  null-torsion D x null (k , y , e) i j = Z.*-cancelʳ-≡ (x i j) (+ 0) (+ suc k)
    (trans (sym (e i j)) (trans (null y i j) (sym (Z.*-zeroˡ (+ suc k)))))

  columns-zero : ∀ {m} (D : Matrix m 0) (y : Matrix 0 1) → D · y ≋ O
  columns-zero D y i j = sum-zero 0

  zero-matrix : ∀ {m n} (D : Matrix m n) → D ≋ O → ∀ (y : Matrix n 1) → D · y ≋ O
  zero-matrix {n = n} D e y i j = trans (·-cong {B = y} e ≋-refl i j)
    (trans (sum-cong-≋ {n} (λ l → Z.*-zeroˡ (y l j))) (sum-zero n))

------------------------------------------------------------------------
-- Every torsion class has a canonical representative.

  null-complete : ∀ {m n} (D : Matrix m n) (x : Matrix m 1) →
    (∀ (y : Matrix n 1) → D · y ≋ O) → Torsion D x → x ≋ D · O ⊞ O
  null-complete D x null t i j = trans (null-torsion D x null t i j)
    (sym (trans (cong (_+ + 0) (·-zeroʳ D i j)) (Z.+-identityˡ _)))

  tail-torsion : ∀ {m n d} {A : Matrix (suc m) (suc n)} {D : Matrix m n} (e : A ≋ corner (+ suc d) D)
    (x : Matrix (suc m) 1) → Torsion A x → Torsion D (tail x)
  tail-torsion {d = d} {D = D} e x (k , y , eq) = k , tail y , λ i j →
    trans (sym (Block.split (+ suc d) D e y (suc i) j)) (eq (suc i) j)

complete : ∀ {m n} {D : Matrix m n} (s : Smith D) (x : Matrix m 1) → Torsion D x →
  ∃ λ (b : Fin (index s)) → ∃ λ (y : Matrix n 1) → x ≋ D · y ⊞ residue s b
complete (no-rows _) x t = zero , O , λ ()
complete (no-cols D) x t = zero , O , null-complete D x (columns-zero D) t
complete (zeros D z) x t = zero , O , null-complete D x (zero-matrix D z) t
complete (pivot d D e dv s) x t =
  pivot-step e dv s x (Residue.cover (suc d) (x zero zero)) (complete s (tail x) (tail-torsion e x t))
  where
  pivot-step : ∀ {m n d} {A : Matrix (suc m) (suc n)} {D : Matrix m n} (e : A ≋ corner (+ suc d) D) dv
    (s : Smith D) (x : Matrix (suc m) 1) →
    (∃ λ a → ∃ λ q → x zero zero ≡ + suc d * q + rep a) →
    (∃ λ c → ∃ λ z → tail x ≋ D · z ⊞ residue s c) →
    ∃ λ (b : Fin (index (pivot d D e dv s))) → ∃ λ (y : Matrix (suc n) 1) →
      x ≋ A · y ⊞ residue (pivot d D e dv s) b
  pivot-step {d = d} {A = A} {D = D} e dv s x (a , q , ex) (c , z , ih) = combine a c , cons q z , row
    where
    split = Block.split (+ suc d) D e (cons q z)
    row : x ≋ A · cons q z ⊞ residue (pivot d D e dv s) (combine a c)
    row zero zero = trans ex (sym (cong₂ _+_ (split zero zero) (residue-combine e dv s a c zero zero)))
    row (suc i) zero = trans (ih i zero)
      (sym (cong₂ _+_ (split (suc i) zero) (residue-combine e dv s a c (suc i) zero)))

------------------------------------------------------------------------
-- Every representative is torsion, and so is its translate by any image vector.

private
  kill : ∀ {m n} {D : Matrix m n} (s : Smith D) (b : Fin (index s)) →
    ∃ λ (z : Matrix n 1) → D · z ≋ scale (+ index s) (residue s b)
  kill (no-rows _) b = O , λ ()
  kill (no-cols D) b = O , λ i j → trans (·-zeroʳ {n = 1} D i j) (sym (Z.*-zeroˡ (+ 1)))
  kill (zeros D z) b = O , λ i j →
    trans (·-zeroʳ {n = 1} D i j) (sym (Z.*-zeroˡ (+ 1)))
  kill (pivot {A = A} d D e dv s) b = cons (rep a * + index s) (scale (+ suc d) w) , row
    where
    a = proj₁ (remQuot {suc d} (index s) b)
    c = proj₂ (remQuot {suc d} (index s) b)
    w = proj₁ (kill s c)
    hw = proj₂ (kill s c)
    arith₁ : ∀ S r h → S * (r * h) ≡ r * (S * h)
    arith₁ = solve-∀
    arith₂ : ∀ r h S → (r * h) * S ≡ r * (S * h)
    arith₂ = solve-∀
    split = Block.split (+ suc d) D e (cons (rep a * + index s) (scale (+ suc d) w))
    row : A · cons (rep a * + index s) (scale (+ suc d) w) ≋ scale (+ (suc d N.* index s)) (residue (pivot d D e dv s) b)
    row zero zero = trans (split zero zero) (trans (arith₁ (+ suc d) (rep a) (+ index s))
      (cong (rep a *_) (sym (Z.pos-* (suc d) (index s)))))
    row (suc i) zero = trans (split (suc i) zero)
      (trans (linear D (+ suc d) w i zero)
        (trans (cong (_* + suc d) (hw i zero))
          (trans (arith₂ (residue s c i zero) (+ index s) (+ suc d)) (cong (residue s c i zero *_) (sym (Z.pos-* (suc d) (index s)))))))

  positive-index : ∀ {m n} {D : Matrix m n} (s : Smith D) → ∃ λ k → index s ≡ suc k
  positive-index (no-rows _) = 0 , refl
  positive-index (no-cols _) = 0 , refl
  positive-index (zeros _ _) = 0 , refl
  positive-index {D = D} (pivot d _ _ _ s) =
    N._+_ (proj₁ (positive-index s)) (d N.* suc (proj₁ (positive-index s))) ,
    cong (suc d N.*_) (proj₂ (positive-index s))

sound : ∀ {m n} {D : Matrix m n} (s : Smith D) (b : Fin (index s)) (y : Matrix n 1) →
  Torsion D (D · y ⊞ residue s b)
sound {D = D} s b y = proj₁ (positive-index s) , scale (+ index s) y ⊞ z , λ i j →
  trans (add D (scale (+ index s) y) z i j)
    (trans (cong₂ _+_ (linear D (+ index s) y i j) (hz i j))
      (trans (sym (Z.*-distribʳ-+ (+ index s) ((D · y) i j) (residue s b i j)))
        (cong (λ t → (D · y ⊞ residue s b) i j * + t) (proj₂ (positive-index s)))))
  where
  z = proj₁ (kill s b)
  hz = proj₂ (kill s b)

------------------------------------------------------------------------
-- Distinct digits give distinct classes.

unique : ∀ {m n} {D : Matrix m n} (s : Smith D) (b b′ : Fin (index s)) (y : Matrix n 1) →
  residue s b ≋ D · y ⊞ residue s b′ → b ≡ b′
unique (no-rows _) zero zero y e = refl
unique (no-cols _) zero zero y e = refl
unique (zeros _ _) zero zero y e = refl
unique (pivot d D e dv s) b b′ y eq = inject b b′
  (Residue.unique (suc d) (proj₁ (remQuot {suc d} (index s) b)) (proj₁ (remQuot {suc d} (index s) b′)) (y zero zero)
    (trans (eq zero zero) (cong (_+ rep (proj₁ (remQuot {suc d} (index s) b′))) (Block.split (+ suc d) D e y zero zero))))
  (unique s (proj₂ (remQuot {suc d} (index s) b)) (proj₂ (remQuot {suc d} (index s) b′)) (tail y)
    (λ i j → trans (eq (suc i) j)
      (cong (_+ residue s (proj₂ (remQuot {suc d} (index s) b′)) i j) (Block.split (+ suc d) D e y (suc i) j))))

------------------------------------------------------------------------
-- The statement, packaged for transport along equivalences.

-- `rep` lists the torsion subgroup of coker A without repetition.
record Listing {m n} (A : Matrix m n) (h : ℕ) : Set where
  field
    rep′ : Fin h → Matrix m 1
    covers : ∀ x → Torsion A x → ∃ λ b → ∃ λ y → x ≋ A · y ⊞ rep′ b
    torsion : ∀ b y → Torsion A (A · y ⊞ rep′ b)
    separates : ∀ b b′ y → rep′ b ≋ A · y ⊞ rep′ b′ → b ≡ b′

diagonal : ∀ {m n} {D : Matrix m n} (s : Smith D) → Listing D (index s)
diagonal s = record { rep′ = residue s ; covers = complete s ; torsion = sound s ; separates = unique s }
