{-# OPTIONS --safe --without-K #-}
-- The second exterior power of a square matrix: when is ∧²A the identity?
--
-- ∧²A is the matrix of 2×2 minors  mn A i k j l = A i j · A k l − A i l · A k j  (rows i < k, columns j < l).
-- Theorem (`wedge²-scalar`): over any commutative ring, for n ≥ 3, ∧²A = I iff A = c·I with c² = 1
-- (`scalar-wedge²` is the converse). For n = 2, ∧²A = det A, so every matrix of determinant 1 has ∧²A = I
-- (`Arithmetic.ExteriorSquareExample`). The ring may have zero divisors: c² = 1 does not force c = ±1 (ℤ/8, c = 3).
-- Proof, without division. For distinct i, k choose a third index j. Put Δ = A_ii A_jj − A_ij A_ji = 1 (minor on
-- rows and columns i, j) and
--     A_ki A_ij − A_kj A_ii = 0,    A_ki A_jj − A_kj A_ji = 0         (minors on rows k,i / k,j, columns i,j).
-- Then A_ki = A_ki·Δ = A_ii (A_ki A_jj − A_kj A_ji) − A_ji (A_ki A_ij − A_kj A_ii) = 0, so A is diagonal. Then
-- A_ii A_jj = 1 for i ≠ j, and for a third index m, A_ii = A_ii (A_jj A_mm) = (A_ii A_jj) A_mm = A_mm, likewise A_jj = A_mm.
-- Source: TauCeti ExteriorPower/Kernel.lean, kernel of ∧² (constructive counterpart, minors instead of the exterior algebra).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
module Arithmetic.ExteriorSquare {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Algebra.Bundles using (CommutativeRing)
open import Polynomial.ListRing.Propositional isRing using (Ring)
open CommutativeRing Ring using (_+_; _*_; -_; 0#; 1#; zeroʳ; zeroˡ; +-identityʳ; +-identityˡ; *-identityˡ; *-identityʳ)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; I)
open import Matrix.IdentityBlocks (CommutativeRing.semiring Ring) using (I-same; I-off)
import Ring.IntegerSolver Ring as S
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Integer.Base using (+_)

-- The 2×2 minor on rows i, k and columns j, l.
mn : ∀ {m} → Matrix m m → Fin m → Fin m → Fin m → Fin m → A
mn B i k j l = B i j * B k l + - (B i l * B k j)

-- ∧²B = I, as an equation between minors for i < k and j < l.
Wedge² : ∀ {m} → Matrix m m → Set
Wedge² B = ∀ i k j l → toℕ i <ₙ toℕ k → toℕ j <ₙ toℕ l → mn B i k j l ≡ mn I i k j l

------------------------------------------------------------------------
-- The identity matrix.

------------------------------------------------------------------------
-- Symmetries of minors; extension of Wedge² to all index orders.

mn-row : ∀ {m} (B : Matrix m m) i k j l → mn B k i j l ≡ - mn B i k j l
mn-row B i k j l = S.solve 4 (λ x y z w → x S.:* y S.:+ S.:- (z S.:* w) S.:= S.:- (w S.:* z S.:+ S.:- (y S.:* x)))
  refl (B k j) (B i l) (B k l) (B i j)

mn-col : ∀ {m} (B : Matrix m m) i k j l → mn B i k l j ≡ - mn B i k j l
mn-col B i k j l = S.solve 4 (λ x y z w → x S.:* y S.:+ S.:- (z S.:* w) S.:= S.:- (z S.:* w S.:+ S.:- (x S.:* y)))
  refl (B i l) (B k j) (B i j) (B k l)

mn-same-row : ∀ {m} (B : Matrix m m) i j l → mn B i i j l ≡ 0#
mn-same-row B i j l = S.solve 2 (λ x y → x S.:* y S.:+ S.:- (y S.:* x) S.:= S.con (+ 0)) refl (B i j) (B i l)

mn-same-col : ∀ {m} (B : Matrix m m) i k j → mn B i k j j ≡ 0#
mn-same-col B i k j = S.solve 2 (λ x y → x S.:* y S.:+ S.:- (x S.:* y) S.:= S.con (+ 0)) refl (B i j) (B k j)

neg-neg : ∀ a → - (- a) ≡ a
neg-neg a = S.solve 1 (λ x → S.:- (S.:- x) S.:= x) refl a

neg-inj : ∀ {a b} → - a ≡ - b → a ≡ b
neg-inj {a} {b} h = trans (sym (neg-neg a)) (trans (cong -_ h) (neg-neg b))

module _ {m} (B : Matrix m m) (i k j l : Fin m) where
  colswap : mn B i k l j ≡ mn I i k l j → mn B i k j l ≡ mn I i k j l
  colswap h = neg-inj (trans (sym (mn-col B i k j l)) (trans h (mn-col I i k j l)))
  rowswap : mn B k i j l ≡ mn I k i j l → mn B i k j l ≡ mn I i k j l
  rowswap h = neg-inj (trans (sym (mn-row B i k j l)) (trans h (mn-row I i k j l)))
  rowEq : i ≡ k → mn B i k j l ≡ mn I i k j l
  rowEq refl = trans (mn-same-row B i j l) (sym (mn-same-row I i j l))
  colEq : j ≡ l → mn B i k j l ≡ mn I i k j l
  colEq refl = trans (mn-same-col B i k j) (sym (mn-same-col I i k j))

extend : ∀ {m} (B : Matrix m m) → Wedge² B → ∀ i k j l → mn B i k j l ≡ mn I i k j l
extend B w i k j l with NP.<-cmp (toℕ i) (toℕ k) | NP.<-cmp (toℕ j) (toℕ l)
... | tri< a _ _ | tri< b _ _ = w i k j l a b
... | tri< a _ _ | tri> _ _ b = colswap B i k j l (w i k l j a b)
... | tri> _ _ a | tri< b _ _ = rowswap B i k j l (w k i j l a b)
... | tri> _ _ a | tri> _ _ b = rowswap B i k j l (colswap B k i j l (w k i l j a b))
... | tri≈ _ e _ | _ = rowEq B i k j l (FP.toℕ-injective e)
... | _ | tri≈ _ e _ = colEq B i k j l (FP.toℕ-injective e)

------------------------------------------------------------------------
-- Matrices of size ≥ 3: a third index.

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

private
  Three : ℕ → ℕ
  Three r = suc (suc (suc r))

  stage₂ : ∀ {r} (i k : Fin (Three r)) → (i ≡ fz ⊎ k ≡ fz) → Σ (Fin (Three r)) (λ j → ¬ j ≡ i × ¬ j ≡ k)
  stage₂ i k h with FP._≟_ (fs fz) i | FP._≟_ (fs fz) k
  ... | no a | no b = fs fz , a , b
  ... | yes refl | yes refl with h
  ...   | inj₁ ()
  ...   | inj₂ ()
  stage₂ .(fs fz) k h | yes refl | no b with h
  ... | inj₁ ()
  ... | inj₂ refl = fs (fs fz) , (λ ()) , (λ ())
  stage₂ i .(fs fz) h | no a | yes refl with h
  ... | inj₁ refl = fs (fs fz) , (λ ()) , (λ ())
  ... | inj₂ ()

third : ∀ {r} (i k : Fin (suc (suc (suc r)))) → Σ (Fin (suc (suc (suc r)))) (λ j → ¬ j ≡ i × ¬ j ≡ k)
third i k with FP._≟_ fz i | FP._≟_ fz k
... | no a | no b = fz , a , b
... | yes refl | _ = stage₂ fz k (inj₁ refl)
... | no a | yes refl = stage₂ i fz (inj₂ refl)

------------------------------------------------------------------------
-- The kernel of ∧² for n ≥ 3.

private
  tri : ∀ aii ajj aij aji aki akj →
        aki * (aii * ajj + - (aij * aji)) ≡ aii * (aki * ajj + - (akj * aji)) + - (aji * (aki * aij + - (akj * aii)))
  tri = S.solve 6 (λ aii ajj aij aji aki akj →
        aki S.:* (aii S.:* ajj S.:+ S.:- (aij S.:* aji)) S.:=
        aii S.:* (aki S.:* ajj S.:+ S.:- (akj S.:* aji)) S.:+ S.:- (aji S.:* (aki S.:* aij S.:+ S.:- (akj S.:* aii)))) refl

  z-mul : ∀ x y → x ≡ 0# → x * y ≡ 0#
  z-mul x y refl = zeroˡ y

  mnI : ∀ {m} (i k j l : Fin m) → mn I i k j l ≡ I i j * I k l + - (I i l * I k j)
  mnI i k j l = refl

module Kernel {r} (B : Matrix (Three r) (Three r)) (w : Wedge² B) where
  W = extend B w

  -- B k i = 0 for k ≠ i.
  off : ∀ k i → ¬ k ≡ i → B k i ≡ 0#
  off k i k≢i with third k i
  ... | j , j≢k , j≢i = final
    where
    E0 : B i i * B j j + - (B i j * B j i) ≡ 1#
    E0 = trans (W i j i j) (trans (cong₂ (λ x y → x + - y) (cong₂ _*_ (I-same i) (I-same j)) (cong₂ _*_ (I-off i j (λ e → j≢i (sym e))) (I-off j i j≢i)))
           (S.solve 0 (S.con (+ 1) S.:* S.con (+ 1) S.:+ S.:- (S.con (+ 0) S.:* S.con (+ 0)) S.:= S.con (+ 1)) refl))
    E1 : B k i * B i j + - (B k j * B i i) ≡ 0#
    E1 = trans (W k i i j) (trans (cong₂ (λ x y → x + - y) (cong₂ _*_ (I-off k i k≢i) (I-off i j (λ e → j≢i (sym e)))) (cong₂ _*_ (I-off k j (λ e → j≢k (sym e))) (I-same i)))
           (S.solve 0 (S.con (+ 0) S.:* S.con (+ 0) S.:+ S.:- (S.con (+ 0) S.:* S.con (+ 1)) S.:= S.con (+ 0)) refl))
    E2 : B k i * B j j + - (B k j * B j i) ≡ 0#
    E2 = trans (W k j i j) (trans (cong₂ (λ x y → x + - y) (cong₂ _*_ (I-off k i k≢i) (I-same j)) (cong₂ _*_ (I-off k j (λ e → j≢k (sym e))) (I-off j i j≢i)))
           (S.solve 0 (S.con (+ 0) S.:* S.con (+ 1) S.:+ S.:- (S.con (+ 0) S.:* S.con (+ 0)) S.:= S.con (+ 0)) refl))
    final : B k i ≡ 0#
    final = trans (sym (trans (cong (B k i *_) E0) (*-identityʳ _)))
              (trans (tri (B i i) (B j j) (B i j) (B j i) (B k i) (B k j))
                (trans (cong₂ (λ x y → B i i * x + - (B j i * y)) E2 E1)
                  (S.solve 2 (λ x y → x S.:* S.con (+ 0) S.:+ S.:- (y S.:* S.con (+ 0)) S.:= S.con (+ 0)) refl (B i i) (B j i))))

  -- B i i · B j j = 1 for i ≠ j.
  diag-prod : ∀ i j → ¬ i ≡ j → B i i * B j j ≡ 1#
  diag-prod i j i≢j = trans (sym (trans (cong (λ x → B i i * B j j + - (x * B j i)) (off i j i≢j)) (trans (cong (λ y → B i i * B j j + - y) (zeroˡ (B j i))) (+-identityʳ-neg _)))) (trans (W i j i j) e)
    where
    +-identityʳ-neg : ∀ x → x + - 0# ≡ x
    +-identityʳ-neg x = S.solve 1 (λ a → a S.:+ S.:- (S.con (+ 0)) S.:= a) refl x
    e : mn I i j i j ≡ 1#
    e = trans (cong₂ (λ x y → x + - y) (cong₂ _*_ (I-same i) (I-same j)) (cong₂ _*_ (I-off i j i≢j) (I-off j i (λ e → i≢j (sym e)))))
          (S.solve 0 (S.con (+ 1) S.:* S.con (+ 1) S.:+ S.:- (S.con (+ 0) S.:* S.con (+ 0)) S.:= S.con (+ 1)) refl)

  -- B i i = B m m for i ≠ m.
  diag-eq : ∀ i m → ¬ i ≡ m → B i i ≡ B m m
  diag-eq i m i≢m with third i m
  ... | j , j≢i , j≢m =
    trans (sym (trans (cong (B i i *_) (diag-prod j m j≢m)) (*-identityʳ _)))
      (trans (S.solve 3 (λ x y z → x S.:* (y S.:* z) S.:= (x S.:* y) S.:* z) refl (B i i) (B j j) (B m m))
        (trans (cong (_* B m m) (diag-prod i j (λ e → j≢i (sym e)))) (*-identityˡ _)))

  -- B = c·I with c = B 0 0.
  scalar : ∀ i j → B i j ≡ B fz fz * I i j
  scalar i j with FP._≟_ i j
  ... | no i≢j = trans (off i j i≢j) (sym (trans (cong (B fz fz *_) (I-off i j i≢j)) (zeroʳ _)))
  ... | yes refl = trans (c-eq i) (sym (trans (cong (B fz fz *_) (I-same i)) (*-identityʳ _)))
    where
    c-eq : ∀ i → B i i ≡ B fz fz
    c-eq i with FP._≟_ i fz
    ... | yes refl = refl
    ... | no i≢0 = diag-eq i fz i≢0

  c² : B fz fz * B fz fz ≡ 1#
  c² = trans (cong (B fz fz *_) (diag-eq fz (fs fz) (λ ()))) (diag-prod fz (fs fz) (λ ()))

-- Theorem: for n ≥ 3, ∧²B = I iff B = c·I with c² = 1 (any commutative ring).
wedge²-scalar : ∀ {r} (B : Matrix (Three r) (Three r)) → Wedge² B →
  Σ A (λ c → c * c ≡ 1# × ∀ i j → B i j ≡ c * I i j)
wedge²-scalar B w = B fz fz , Kernel.c² B w , Kernel.scalar B w

scalar-wedge² : ∀ {m} (B : Matrix m m) c → c * c ≡ 1# → (∀ i j → B i j ≡ c * I i j) → Wedge² B
scalar-wedge² B c c² s i k j l _ _ =
  trans (cong₂ (λ x y → x + - y) (cong₂ _*_ (s i j) (s k l)) (cong₂ _*_ (s i l) (s k j)))
    (trans (S.solve 5 (λ c x y z t → (c S.:* x) S.:* (c S.:* y) S.:+ S.:- ((c S.:* z) S.:* (c S.:* t))
                          S.:= (c S.:* c) S.:* (x S.:* y S.:+ S.:- (z S.:* t))) refl c (I i j) (I k l) (I i l) (I k j))
      (trans (cong (_* mn I i k j l) c²) (*-identityˡ _)))
