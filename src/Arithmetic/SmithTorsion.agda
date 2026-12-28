{-# OPTIONS --safe --without-K #-}
-- The torsion subgroup of coker A for any integer matrix A, and its order.
--
-- Let U·A·V = D be a Smith form (unimodular U, V). A column x ∈ ℤᵐ is torsion modulo im A
-- when some positive multiple of x is A·y. The map x ↦ U·x carries torsion classes of coker A
-- onto those of coker D, so U⁻¹ applied to the diagonal representatives of
-- `Arithmetic.SmithTorsionDiagonal` lists the torsion classes of coker A without repetition.
-- Their number is d = d₁⋯d_r, the product of the pivots. `Arithmetic.SmithMinor.Certificate`
-- shows that d is the greatest common divisor of the r×r minors of A, where r is the rank.
-- Neither full rank nor a splitting of coker A is assumed.
--
-- Reference: the structure theorem for finitely generated modules over a PID (Lang, Algebra,
-- XV Thm 2.1), here in constructive Smith-coordinate form.
module Arithmetic.SmithTorsion where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Equivalence Z.+-*-commutativeRing
  using (Equivalent; Invertible; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Integer.Smith using (Result)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Arithmetic.Saturation using (scale; linear)
open import Arithmetic.MatrixIndex using (_⊞_; add; index)
open import Arithmetic.SmithTorsionDiagonal using (Torsion; Listing; diagonal)
import Arithmetic.SmithMinor as Minor

private
  -- Q·P = I lets Q cancel P on columns.
  cancel : ∀ {k} {P Q : Matrix k k} → Q · P ≋ I → (x : Matrix k 1) → Q · (P · x) ≋ x
  cancel {P = P} {Q} eq x = ≋-trans (≋-sym (·-assoc Q P x))
    (≋-trans (·-cong {B = x} eq ≋-refl) (·-identityˡ x))

  torsion-cong : ∀ {m n} {A : Matrix m n} {x x′ : Matrix m 1} → x ≋ x′ → Torsion A x′ → Torsion A x
  torsion-cong q (k , y , e) = k , y , λ i j → trans (e i j) (cong (_* + suc k) (sym (q i j)))

module _ {m n} {A D : Matrix m n} (eqv : Equivalent A D) where
  private
    U = left-factor eqv
    V = right-factor eqv
    Ui = inverse (left-invertible eqv)
    Vi = inverse (right-invertible eqv)
    U-Ui = cancel {P = Ui} {Q = U} (right (left-invertible eqv))
    Ui-U = cancel {P = U} {Q = Ui} (left (left-invertible eqv))
    V-Vi = cancel {P = Vi} {Q = V} (right (right-invertible eqv))

    -- U·A·y = D·(V⁻¹·y) and A·V·w = U⁻¹·D·w.
    through : ∀ (y : Matrix n 1) → U · (A · y) ≋ D · (Vi · y)
    through y = ≋-sym (≋-trans (·-cong {B = Vi · y} (≋-sym (certificate eqv)) ≋-refl)
      (≋-trans (·-assoc (U · A) V (Vi · y))
        (≋-trans (·-cong {A = U · A} ≋-refl (V-Vi y)) (·-assoc U A y))))

    back : ∀ (w : Matrix n 1) → A · (V · w) ≋ Ui · (D · w)
    back w = ≋-sym (≋-trans (·-cong {A = Ui} ≋-refl (·-cong {B = w} (≋-sym (certificate eqv)) ≋-refl))
      (≋-trans (·-cong {A = Ui} ≋-refl (·-assoc (U · A) V w))
        (≋-trans (·-cong {A = Ui} ≋-refl (·-assoc U A (V · w))) (Ui-U (A · (V · w))))))

    to-diagonal : ∀ x → Torsion A x → Torsion D (U · x)
    to-diagonal x (k , y , e) = k , Vi · y , λ i j →
      trans (sym (through y i j)) (trans (·-cong {A = U} ≋-refl e i j) (linear U (+ suc k) x i j))

    from-diagonal : ∀ x → Torsion D (U · x) → Torsion A x
    from-diagonal x (k , w , e) = k , V · w , λ i j →
      trans (back w i j) (trans (·-cong {A = Ui} ≋-refl e i j)
        (trans (linear Ui (+ suc k) (U · x) i j) (cong (_* + suc k) (Ui-U x i j))))

  -- Listings of the torsion classes transport along Smith equivalence.
  transport : ∀ {h} → Listing D h → Listing A h
  transport {h} L = record
    { rep′ = λ b → Ui · rep′ b
    ; covers = covers′
    ; torsion = torsion′
    ; separates = separates′
    }
    where
    open Listing L
    covers′ : ∀ x → Torsion A x → ∃ λ b → ∃ λ y → x ≋ A · y ⊞ Ui · rep′ b
    covers′ x t = finish x (covers (U · x) (to-diagonal x t))
      where
      finish : ∀ x → (∃ λ b → ∃ λ w → U · x ≋ D · w ⊞ rep′ b) →
        ∃ λ b → ∃ λ y → x ≋ A · y ⊞ Ui · rep′ b
      finish x (b , w , ex) = b , V · w , λ i j →
        trans (sym (Ui-U x i j)) (trans (·-cong {A = Ui} ≋-refl ex i j)
          (trans (add Ui (D · w) (rep′ b) i j) (cong (_+ (Ui · rep′ b) i j) (sym (back w i j)))))

    torsion′ : ∀ b y → Torsion A (A · y ⊞ Ui · rep′ b)
    torsion′ b y = from-diagonal (A · y ⊞ Ui · rep′ b)
      (torsion-cong {A = D} {x = U · (A · y ⊞ Ui · rep′ b)} {x′ = D · (Vi · y) ⊞ rep′ b} (λ i j →
      trans (add U (A · y) (Ui · rep′ b) i j)
        (cong₂′ (through y i j) (U-Ui (rep′ b) i j))) (torsion b (Vi · y)))
      where
      cong₂′ : ∀ {a a′ c c′ : ℤ} → a ≡ a′ → c ≡ c′ → a + c ≡ a′ + c′
      cong₂′ refl refl = refl

    separates′ : ∀ b b′ y → Ui · rep′ b ≋ A · y ⊞ Ui · rep′ b′ → b ≡ b′
    separates′ b b′ y e = separates b b′ (Vi · y) λ i j →
      trans (sym (U-Ui (rep′ b) i j)) (trans (·-cong {A = U} ≋-refl e i j)
        (trans (add U (A · y) (Ui · rep′ b′) i j)
          (cong₂′ (through y i j) (U-Ui (rep′ b′) i j))))
      where
      cong₂′ : ∀ {a a′ c c′ : ℤ} → a ≡ a′ → c ≡ c′ → a + c ≡ a′ + c′
      cong₂′ refl refl = refl

-- The order d of the torsion subgroup of coker A is the gcd of the r×r minors of A, r = rank.
record TorsionOrder {m n} (A : Matrix m n) (r d : ℕ) : Set where
  field
    listing : Listing A d
    divides : ∀ (i : Fin r → Fin m) (j : Fin r → Fin n) → + d ∣ det (λ a b → A (i a) (j b))
    greatest : ∀ h → (∀ (i : Fin r → Fin m) (j : Fin r → Fin n) → h ∣ det (λ a b → A (i a) (j b))) →
      h ∣ + d

torsion-order : ∀ {m n} {A : Matrix m n} (s : Result A) →
  TorsionOrder A (Minor.Certificate.r s) (Minor.Certificate.d s)
torsion-order s = record
  { listing = transport (Result.equivalent s) (diagonal (Result.normal s))
  ; divides = Minor.Certificate.minor s
  ; greatest = Minor.Certificate.greatest s
  }
