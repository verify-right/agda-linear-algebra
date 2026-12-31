{-# OPTIONS --safe --without-K #-}
-- Every rational symmetric matrix is congruent to a diagonal matrix.
--   signed      : G = L·diag(d)·Lᵀ with d of any sign and L invertible
--   diagonalises : M·G·Mᵀ = diag(d) for the inverse M of L
--   congruence  : such a decomposition of E·G·Eᵀ gives one of G when E is invertible
-- Symmetric elimination on the leading entry a of G, with first row v:
--   a ≠ 0: recurse on the Schur complement C − v·vᵀ/a;
--   a = 0, v = 0: recurse on C;
--   a = 0, b = vₖ ≠ 0: add t times row and column k to row and column 0, where
--     t = ±1 makes the new leading entry 2tb + t²Gₖₖ nonzero, then pivot.
-- The counts of positive, negative and zero weights are in `Matrix.SignedLDLInertia`.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, §4.5 (congruence and Sylvester's law of inertia).
module Matrix.SignedLDL where

open import Data.Rational.Base
open import Data.Integer.Base using () renaming (+_ to ℤ+)
open import Data.Rational.Properties
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Functional using (_∷_)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing)
  using (sum; sum-cong-≋; sum-zero; I; _·_; _≋_; delta-left; ·-identityˡ; ·-assoc; ·-cong)
open import Matrix.DiagonalForm
open import Matrix.LDLDecision using (Mat; bil-basis; module Pivot)
open +-*-Solver
open ≡-Reasoning

private
  variable n : ℕ

record Signed (G : Mat n) : Set where
  field
    L M : Mat n
    d : Fin n → ℚ
    factors : Factors G L d
    right-inverse : L · M ≋ I
    left-inverse : M · L ≋ I

I-sym : (i k : Fin n) → I i k ≡ I k i
I-sym fzero fzero = refl
I-sym fzero (fsuc k) = refl
I-sym (fsuc i) fzero = refl
I-sym (fsuc i) (fsuc k) = I-sym i k

diagonalises : {G : Mat n} (S : Signed G) (i k : Fin n) →
  bil G (Signed.M S i) (Signed.M S k) ≡ I i k * Signed.d S k
diagonalises {n} {G} S i k = begin
  bil G (M i) (M k)                                ≡⟨ diagonal-bil {L = L} {d} factors (M i) (M k) ⟩
  sum (λ j → (M · L) i j * (d j * (M · L) k j))    ≡⟨ sum-cong-≋ {n} (λ j → cong₂ (λ p q → p * (d j * q)) (left-inverse i j) (left-inverse k j)) ⟩
  sum (λ j → I i j * (d j * I k j))                ≡⟨ delta-left i (λ j → d j * I k j) ⟩
  d i * I k i                                      ≡⟨ entry d i k ⟩
  I i k * d k                                      ∎
  where
  open Signed S
  entry : ∀ {m} (f : Fin m → ℚ) (i k : Fin m) → f i * I k i ≡ I i k * f k
  entry f fzero fzero = *-comm (f fzero) 1ℚ
  entry f fzero (fsuc k) = trans (*-zeroʳ (f fzero)) (sym (*-zeroˡ (f (fsuc k))))
  entry f (fsuc i) fzero = trans (*-zeroʳ (f (fsuc i))) (sym (*-zeroˡ (f fzero)))
  entry f (fsuc i) (fsuc k) = entry (λ j → f (fsuc j)) i k

------------------------------------------------------------------------
-- Change of basis: `pull E G` is E·G·Eᵀ.

pull : Mat n → Mat n → Mat n
pull E G i k = bil G (E i) (E k)

private
  bil-congˡ : (G : Mat n) {x x′ : Fin n → ℚ} (y : Fin n → ℚ) → (∀ i → x i ≡ x′ i) → bil G x y ≡ bil G x′ y
  bil-congˡ G y e = dot-congˡ (λ i → dot (G i) y) e

  bil-congʳ : (G : Mat n) (x : Fin n → ℚ) {y y′ : Fin n → ℚ} → (∀ i → y i ≡ y′ i) → bil G x y ≡ bil G x y′
  bil-congʳ G x e = dot-congʳ x (λ i → dot-congʳ (G i) e)

bil-pull : (E G : Mat n) (x y : Fin n → ℚ) → bil (pull E G) x y ≡ bil G (coord E x) (coord E y)
bil-pull E G x y = sym (trans (dot-assoc x E (λ r → dot (G r) (coord E y))) (dot-congʳ x row))
  where
  W : Mat _
  W r k = dot (G r) (E k)
  column : ∀ r → dot (G r) (coord E y) ≡ dot (W r) y
  column r = begin
    dot (G r) (coord E y)          ≡⟨ dot-comm (G r) (coord E y) ⟩
    dot (coord E y) (G r)          ≡⟨ dot-assoc y E (G r) ⟩
    dot y (λ k → dot (E k) (G r))  ≡⟨ dot-congʳ y (λ k → dot-comm (E k) (G r)) ⟩
    dot y (W r)                    ≡⟨ dot-comm y (W r) ⟩
    dot (W r) y                    ∎
  row : ∀ i → dot (E i) (λ r → dot (G r) (coord E y)) ≡ dot (pull E G i) y
  row i = begin
    dot (E i) (λ r → dot (G r) (coord E y))  ≡⟨ dot-congʳ (E i) column ⟩
    dot (E i) (λ r → dot (W r) y)            ≡⟨ sym (dot-assoc (E i) W y) ⟩
    dot (λ k → dot (E i) (λ r → W r k)) y    ∎

congruence : {G : Mat n} (E F : Mat n) → E · F ≋ I → F · E ≋ I → Signed (pull E G) → Signed G
congruence {n} {G} E F EF FE S = record
  { L = F · L ; M = M · E ; d = d ; factors = eq
  ; right-inverse = λ i k → trans (·-assoc F L (M · E) i k)
      (trans (·-cong {A = F} {A′ = F} (λ _ _ → refl) absorbˡ i k) (FE i k))
  ; left-inverse = λ i k → trans (·-assoc M E (F · L) i k)
      (trans (·-cong {A = M} {A′ = M} (λ _ _ → refl) absorbʳ i k) (left-inverse i k))
  }
  where
  open Signed S
  absorbˡ : L · (M · E) ≋ E
  absorbˡ i k = trans (sym (·-assoc L M E i k))
    (trans (·-cong {B = E} {B′ = E} right-inverse (λ _ _ → refl) i k) (·-identityˡ E i k))
  absorbʳ : E · (F · L) ≋ L
  absorbʳ i k = trans (sym (·-assoc E F L i k))
    (trans (·-cong {B = L} {B′ = L} EF (λ _ _ → refl) i k) (·-identityˡ L i k))
  eq : Factors G (F · L) d
  eq i k = begin
    G i k                        ≡⟨ sym (bil-basis G i k) ⟩
    bil G (I i) (I k)            ≡⟨ sym (trans (bil-congˡ G (coord E (F k)) (FE i)) (bil-congʳ G (I i) (FE k))) ⟩
    bil G (coord E (F i)) (coord E (F k)) ≡⟨ sym (bil-pull E G (F i) (F k)) ⟩
    bil (pull E G) (F i) (F k)   ≡⟨ diagonal-bil {L = L} {d} factors (F i) (F k) ⟩
    sum (λ j → (F · L) i j * (d j * (F · L) k j))
      ≡⟨ sum-cong-≋ {n} (λ j → sym (*-assoc ((F · L) i j) (d j) ((F · L) k j))) ⟩
    sum (λ j → (F · L) i j * d j * (F · L) k j) ∎

------------------------------------------------------------------------
-- The elementary matrix adding t times row k+1 to row 0.

shear : ℚ → Fin n → Mat (suc n)
shear t k fzero j = I fzero j + t * I (fsuc k) j
shear t k (fsuc i) j = I (fsuc i) j

private
  coord-I : (A : Mat n) (i j : Fin n) → coord A (I i) j ≡ A i j
  coord-I A i j = delta-left i (λ r → A r j)

  shear-inverse : (s t : ℚ) (k : Fin n) → t + s ≡ 0ℚ → shear s k · shear t k ≋ I
  shear-inverse s t k e fzero j = begin
    dot (λ r → I fzero r + s * I (fsuc k) r) (λ r → shear t k r j)
      ≡⟨ dot-+ˡ (I fzero) (λ r → s * I (fsuc k) r) (λ r → shear t k r j) ⟩
    coord (shear t k) (I fzero) j + dot (λ r → s * I (fsuc k) r) (λ r → shear t k r j)
      ≡⟨ cong₂ _+_ (coord-I (shear t k) fzero j)
           (trans (dot-*ˡ s (I (fsuc k)) (λ r → shear t k r j)) (cong (s *_) (coord-I (shear t k) (fsuc k) j))) ⟩
    I fzero j + t * I (fsuc k) j + s * I (fsuc k) j
      ≡⟨ solve 4 (λ z t s u → z :+ t :* u :+ s :* u := z :+ (t :+ s) :* u) refl (I fzero j) t s (I (fsuc k) j) ⟩
    I fzero j + (t + s) * I (fsuc k) j
      ≡⟨ cong (λ c → I fzero j + c * I (fsuc k) j) e ⟩
    I fzero j + 0ℚ * I (fsuc k) j
      ≡⟨ trans (cong (I fzero j +_) (*-zeroˡ (I (fsuc k) j))) (+-identityʳ (I fzero j)) ⟩
    I fzero j ∎
  shear-inverse s t k e (fsuc i) j = coord-I (shear t k) (fsuc i) j

-- The new leading entry.
shear-corner : (G : Mat (suc n)) → Symmetric G → ∀ t k →
  pull (shear t k) G fzero fzero ≡
  G fzero fzero + t * G fzero (fsuc k) + t * (G fzero (fsuc k) + t * G (fsuc k) (fsuc k))
shear-corner G s t k = begin
  bil G u u
    ≡⟨ expand u ⟩
  bil G e₀ u + t * bil G eₖ u
    ≡⟨ cong₂ (λ p q → p + t * q) (right e₀) (right eₖ) ⟩
  (bil G e₀ e₀ + t * bil G e₀ eₖ) + t * (bil G eₖ e₀ + t * bil G eₖ eₖ)
    ≡⟨ cong₂ (λ p q → p + t * q)
         (cong₂ (λ p q → p + t * q) (bil-basis G fzero fzero) (bil-basis G fzero (fsuc k)))
         (cong₂ (λ p q → p + t * q) (trans (bil-basis G (fsuc k) fzero) (s (fsuc k) fzero))
           (bil-basis G (fsuc k) (fsuc k))) ⟩
  G fzero fzero + t * G fzero (fsuc k) + t * (G fzero (fsuc k) + t * G (fsuc k) (fsuc k)) ∎
  where
  e₀ eₖ u : Fin _ → ℚ
  e₀ = I fzero
  eₖ = I (fsuc k)
  u = shear t k fzero
  expand : ∀ y → bil G u y ≡ bil G e₀ y + t * bil G eₖ y
  expand y = trans (dot-+ˡ e₀ (λ j → t * eₖ j) (λ i → dot (G i) y))
    (cong (bil G e₀ y +_) (dot-*ˡ t eₖ (λ i → dot (G i) y)))
  right : ∀ x → bil G x u ≡ bil G x e₀ + t * bil G x eₖ
  right x = trans (bil-sym G s x u) (trans (expand x)
    (cong₂ (λ p q → p + t * q) (bil-sym G s e₀ x) (bil-sym G s eₖ x)))

------------------------------------------------------------------------
-- One elimination step: L = [1 0; l L′] has inverse [1 0; −M′l M′].

private
  lift : (G : Mat (suc n)) (G-sym : Symmetric G) (a : ℚ) (l : Fin n → ℚ)
    (corner : G fzero fzero ≡ a) (row : ∀ k → G fzero (fsuc k) ≡ a * l k) →
    Signed (Pivot.schur G G-sym a l corner row) → Signed G
  lift {n} G G-sym a l corner row S = record
    { L = P.extend L ; M = M⁺ ; d = a ∷ d ; factors = P.extend-factors L d factors
    ; right-inverse = right ; left-inverse = left }
    where
    module P = Pivot G G-sym a l corner row
    open Signed S
    Ml : Fin n → ℚ
    Ml j = dot (M j) l
    M⁺ : Mat (suc n)
    M⁺ fzero = 1ℚ ∷ (λ _ → 0ℚ)
    M⁺ (fsuc j) = (- Ml j) ∷ M j
    zeroˡ-sum : ∀ (f : Fin n → ℚ) → sum (λ j → 0ℚ * f j) ≡ 0ℚ
    zeroˡ-sum f = trans (sum-cong-≋ {n} (λ j → *-zeroˡ (f j))) (sum-zero n)
    zeroʳ-sum : ∀ (f : Fin n → ℚ) → sum (λ j → f j * 0ℚ) ≡ 0ℚ
    zeroʳ-sum f = trans (sum-cong-≋ {n} (λ j → *-zeroʳ (f j))) (sum-zero n)
    negated : ∀ (f g : Fin n → ℚ) → dot f (λ j → - g j) ≡ - dot f g
    negated f g = begin
      dot f (λ j → - g j)      ≡⟨ dot-congʳ f (λ j → solve 1 (λ x → :- x := con (- 1ℚ) :* x) refl (g j)) ⟩
      dot f (λ j → - 1ℚ * g j) ≡⟨ dot-comm f _ ⟩
      dot (λ j → - 1ℚ * g j) f ≡⟨ dot-*ˡ (- 1ℚ) g f ⟩
      - 1ℚ * dot g f           ≡⟨ solve 1 (λ x → con (- 1ℚ) :* x := :- x) refl (dot g f) ⟩
      - dot g f                ≡⟨ cong -_ (dot-comm g f) ⟩
      - dot f g                ∎
    LMl : ∀ i → dot (L i) Ml ≡ l i
    LMl i = begin
      dot (L i) (λ j → dot (M j) l)        ≡⟨ sym (dot-assoc (L i) M l) ⟩
      dot ((L · M) i) l                    ≡⟨ dot-congˡ l (right-inverse i) ⟩
      dot (I i) l                          ≡⟨ delta-left i l ⟩
      l i                                  ∎
    top : ∀ (x : ℚ) (f g : Fin n → ℚ) → 1ℚ * x + sum (λ j → 0ℚ * g j) ≡ x
    top x f g = trans (cong₂ _+_ (*-identityˡ x) (zeroˡ-sum g)) (+-identityʳ x)
    right : P.extend L · M⁺ ≋ I
    right fzero fzero = top 1ℚ Ml (λ j → - Ml j)
    right fzero (fsuc k) = top 0ℚ Ml (λ j → M j k)
    right (fsuc i) fzero = begin
      l i * 1ℚ + dot (L i) (λ j → - Ml j)   ≡⟨ cong₂ _+_ (*-identityʳ (l i)) (trans (negated (L i) Ml) (cong -_ (LMl i))) ⟩
      l i + - l i                           ≡⟨ +-inverseʳ (l i) ⟩
      0ℚ                                    ∎
    right (fsuc i) (fsuc k) = trans (cong₂ _+_ (*-zeroʳ (l i)) (right-inverse i k)) (+-identityˡ (I i k))
    left : M⁺ · P.extend L ≋ I
    left fzero fzero = top 1ℚ l l
    left fzero (fsuc k) = top 0ℚ l (λ j → L j k)
    left (fsuc j) fzero = begin
      - Ml j * 1ℚ + dot (M j) l   ≡⟨ cong (_+ Ml j) (*-identityʳ (- Ml j)) ⟩
      - Ml j + Ml j               ≡⟨ +-inverseˡ (Ml j) ⟩
      0ℚ                          ∎
    left (fsuc j) (fsuc k) = trans (cong₂ _+_ (*-zeroʳ (- Ml j)) (left-inverse j k)) (+-identityˡ (I j k))

  -- A nonzero leading entry.
  module Leading (G : Mat (suc n)) (G-sym : Symmetric G) (a≢0 : G fzero fzero ≢ 0ℚ) where
    private
      a = G fzero fzero
      instance
        nz : NonZero a
        nz = ≢-nonZero a≢0
      l : Fin n → ℚ
      l k = G fzero (fsuc k) * 1/ a
      row : ∀ k → G fzero (fsuc k) ≡ a * l k
      row k = sym (trans (cong (a *_) (*-comm (G fzero (fsuc k)) (1/ a)))
        (trans (sym (*-assoc a (1/ a) (G fzero (fsuc k))))
          (trans (cong (_* G fzero (fsuc k)) (*-inverseʳ a)) (*-identityˡ (G fzero (fsuc k))))))
      module P = Pivot G G-sym a l refl row

    schur : Mat n
    schur = P.schur

    schur-sym : Symmetric schur
    schur-sym = P.schur-sym

    finish : Signed schur → Signed G
    finish = lift G G-sym a l refl row

  -- t = 1 or t = −1 makes t·b + t·(b + t·c) nonzero when b ≠ 0.
  multiplier : ∀ b c → b ≢ 0ℚ → ∃ λ t → 0ℚ + t * b + t * (b + t * c) ≢ 0ℚ
  multiplier b c b≢0 with 0ℚ + 1ℚ * b + 1ℚ * (b + 1ℚ * c) ≟ 0ℚ
  ... | no ne = 1ℚ , ne
  ... | yes plus = - 1ℚ , λ minus → b≢0 (*-cancelˡ-/4 (begin
      (ℤ+ 4 / 1) * b
        ≡⟨ solve 2 (λ b c → con (ℤ+ 4 / 1) :* b
             := (con 0ℚ :+ con 1ℚ :* b :+ con 1ℚ :* (b :+ con 1ℚ :* c))
                :- (con 0ℚ :+ con (- 1ℚ) :* b :+ con (- 1ℚ) :* (b :+ con (- 1ℚ) :* c))) refl b c ⟩
      (0ℚ + 1ℚ * b + 1ℚ * (b + 1ℚ * c)) - (0ℚ + - 1ℚ * b + - 1ℚ * (b + - 1ℚ * c))
        ≡⟨ cong₂ _-_ plus minus ⟩
      0ℚ ∎))
    where
    *-cancelˡ-/4 : (ℤ+ 4 / 1) * b ≡ 0ℚ → b ≡ 0ℚ
    *-cancelˡ-/4 e = trans (solve 1 (λ b → b := con (ℤ+ 1 / 4) :* (con (ℤ+ 4 / 1) :* b)) refl b)
      (cong ((ℤ+ 1 / 4) *_) e)

------------------------------------------------------------------------

signed : (G : Mat n) → Symmetric G → Signed G
signed {zero} G s = record
  { L = λ () ; M = λ () ; d = λ () ; factors = λ () ; right-inverse = λ () ; left-inverse = λ () }
signed {suc n} G s with G fzero fzero ≟ 0ℚ
... | no a≢0 = Leading.finish G s a≢0 (signed (Leading.schur G s a≢0) (Leading.schur-sym G s a≢0))
... | yes a≡0 with any? (λ k → ¬? (G fzero (fsuc k) ≟ 0ℚ))
...   | no none = lift G s 0ℚ (λ _ → 0ℚ) a≡0 zero-row (signed P.schur P.schur-sym)
  where
  zero-row : ∀ k → G fzero (fsuc k) ≡ 0ℚ * 0ℚ
  zero-row k with G fzero (fsuc k) ≟ 0ℚ
  ... | yes e = e
  ... | no ne = ⊥-elim (none (k , ne))
  module P = Pivot G s 0ℚ (λ _ → 0ℚ) a≡0 zero-row
...   | yes (k , b≢0) with multiplier (G fzero (fsuc k)) (G (fsuc k) (fsuc k)) b≢0
...     | t , ne = congruence (shear t k) (shear (- t) k)
  (shear-inverse t (- t) k (+-inverseˡ t)) (shear-inverse (- t) t k (+-inverseʳ t))
  (Leading.finish H H-sym H≢0 (signed (Leading.schur H H-sym H≢0) (Leading.schur-sym H H-sym H≢0)))
  where
  H : Mat (suc n)
  H = pull (shear t k) G
  H-sym : Symmetric H
  H-sym i j = bil-sym G s (shear t k i) (shear t k j)
  H≢0 : H fzero fzero ≢ 0ℚ
  H≢0 e = ne (trans (cong (λ a → a + t * G fzero (fsuc k) + t * (G fzero (fsuc k) + t * G (fsuc k) (fsuc k))) (sym a≡0))
    (trans (sym (shear-corner G s t k)) e))
