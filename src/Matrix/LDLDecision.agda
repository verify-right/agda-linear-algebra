{-# OPTIONS --safe --without-K #-}
-- Semidefiniteness of a rational symmetric matrix, with evidence.
--   decide        : G = L·diag(d)·Lᵀ with d ≥ 0, or a vector x with xᵀGx < 0
--   psd-factorize : xᵀGx ≥ 0 for all x implies such a factorisation
-- Symmetric elimination on the leading entry a of G, with first row v:
--   a < 0: e₀ is negative;
--   a > 0: recurse on the Schur complement C − v·vᵀ/a;
--   a = 0, v = 0: recurse on C;
--   a = 0, v ≠ 0: a standard basis vector or `radical-test` is negative.
-- The two recursive cases are one (`Pivot`): for v = a·l,
--   xᵀGx = a(x₀ + l·y)² + yᵀ(C − a·l·lᵀ)y,   x = (x₀, y).
-- The checker of such certificates is `Matrix.LDLCertificate` in agda-math.
-- Reference: G. H. Golub, C. F. Van Loan, Matrix Computations, 4th ed.,
-- Johns Hopkins University Press, 2013, §4.1–4.2 (LDLᵀ, semidefinite case).
module Matrix.LDLDecision where

open import Data.Rational.Base
open import Data.Rational.Properties
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Functional using (_∷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no; ¬?)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (sum; sum-cong-≋; sum-zero; I; delta-left)
open import Matrix.DiagonalForm
open import Matrix.SymmetricForm using (module Form)
open +-*-Solver
open ≡-Reasoning

private
  variable n : ℕ

Mat : ℕ → Set
Mat n = Fin n → Fin n → ℚ

record Factorization (G : Mat n) : Set where
  field
    L : Mat n
    d : Fin n → ℚ
    d-nonneg : ∀ j → 0ℚ ≤ d j
    factors : Factors G L d

record NegativeVector (G : Mat n) : Set where
  field
    vector : Fin n → ℚ
    form<0 : form G vector < 0ℚ

Decision : Mat n → Set
Decision G = Factorization G ⊎ NegativeVector G

-- eᵢᵀ G eₖ = G i k.
bil-basis : (G : Mat n) (i k : Fin n) → bil G (I i) (I k) ≡ G i k
bil-basis G i k = trans (delta-left i (λ r → dot (G r) (I k))) (trans (dot-comm (G i) (I k)) (delta-left k (G i)))

private
  sum-all-zero : (f : Fin n → ℚ) → (∀ i → f i ≡ 0ℚ) → sum f ≡ 0ℚ
  sum-all-zero {n} f e = trans (sum-cong-≋ {n} e) (sum-zero n)

------------------------------------------------------------------------
-- One elimination step: the first row of G is a·(1, l), with a ≥ 0.

module Pivot (G : Mat (suc n)) (G-sym : Symmetric G) (a : ℚ) (l : Fin n → ℚ)
  (corner : G fzero fzero ≡ a) (row : ∀ k → G fzero (fsuc k) ≡ a * l k) where

  schur : Mat n
  schur i k = G (fsuc i) (fsuc k) - a * (l i * l k)

  schur-sym : Symmetric schur
  schur-sym i k = cong₂ (λ p q → p - a * q) (G-sym (fsuc i) (fsuc k)) (*-comm (l i) (l k))

  private
    column : ∀ i → G (fsuc i) fzero ≡ a * l i
    column i = trans (G-sym (fsuc i) fzero) (row i)

    inner : Mat n
    inner i k = G (fsuc i) (fsuc k)

    first : ∀ x₀ y → dot (G fzero) (x₀ ∷ y) ≡ a * x₀ + a * dot l y
    first x₀ y = cong₂ _+_ (cong (_* x₀) corner)
      (trans (dot-congˡ y row) (dot-*ˡ a l y))

    rest : ∀ x₀ y i → dot (G (fsuc i)) (x₀ ∷ y) ≡ (a * x₀ + a * dot l y) * l i + dot (schur i) y
    rest x₀ y i = begin
      G (fsuc i) fzero * x₀ + dot (inner i) y
        ≡⟨ cong₂ _+_ (cong (_* x₀) (column i)) split ⟩
      a * l i * x₀ + (dot (schur i) y + a * l i * dot l y)
        ≡⟨ solve 5 (λ a li x s t → a :* li :* x :+ (s :+ a :* li :* t) := (a :* x :+ a :* t) :* li :+ s)
             refl a (l i) x₀ (dot (schur i) y) (dot l y) ⟩
      (a * x₀ + a * dot l y) * l i + dot (schur i) y ∎
      where
      split : dot (inner i) y ≡ dot (schur i) y + a * l i * dot l y
      split = begin
        dot (inner i) y
          ≡⟨ dot-congˡ y (λ k → solve 4 (λ c a p q → c := (c :- a :* (p :* q)) :+ a :* p :* q)
                                  refl (inner i k) a (l i) (l k)) ⟩
        dot (λ k → schur i k + a * l i * l k) y
          ≡⟨ dot-+ˡ (schur i) (λ k → a * l i * l k) y ⟩
        dot (schur i) y + dot (λ k → a * l i * l k) y
          ≡⟨ cong (dot (schur i) y +_) (dot-*ˡ (a * l i) l y) ⟩
        dot (schur i) y + a * l i * dot l y ∎

  form-split : ∀ x₀ y → form G (x₀ ∷ y) ≡ a * ((x₀ + dot l y) * (x₀ + dot l y)) + form schur y
  form-split x₀ y = begin
    x₀ * dot (G fzero) (x₀ ∷ y) + dot y (λ i → dot (G (fsuc i)) (x₀ ∷ y))
      ≡⟨ cong₂ _+_ (cong (x₀ *_) (first x₀ y)) tail ⟩
    x₀ * c + (c * dot l y + form schur y)
      ≡⟨ solve 4 (λ a x t s → x :* (a :* x :+ a :* t) :+ ((a :* x :+ a :* t) :* t :+ s)
                              := a :* ((x :+ t) :* (x :+ t)) :+ s) refl a x₀ (dot l y) (form schur y) ⟩
    a * ((x₀ + dot l y) * (x₀ + dot l y)) + form schur y ∎
    where
    c = a * x₀ + a * dot l y
    tail : dot y (λ i → dot (G (fsuc i)) (x₀ ∷ y)) ≡ c * dot l y + form schur y
    tail = begin
      dot y (λ i → dot (G (fsuc i)) (x₀ ∷ y))
        ≡⟨ dot-congʳ y (rest x₀ y) ⟩
      dot y (λ i → c * l i + dot (schur i) y)
        ≡⟨ dot-comm y (λ i → c * l i + dot (schur i) y) ⟩
      dot (λ i → c * l i + dot (schur i) y) y
        ≡⟨ dot-+ˡ (λ i → c * l i) (λ i → dot (schur i) y) y ⟩
      dot (λ i → c * l i) y + dot (λ i → dot (schur i) y) y
        ≡⟨ cong₂ _+_ (dot-*ˡ c l y) (dot-comm (λ i → dot (schur i) y) y) ⟩
      c * dot l y + form schur y ∎

  lift-negative : NegativeVector schur → NegativeVector G
  lift-negative N = record
    { vector = (- dot l y) ∷ y
    ; form<0 = subst (_< 0ℚ) (sym value) (NegativeVector.form<0 N)
    }
    where
    y = NegativeVector.vector N
    value : form G ((- dot l y) ∷ y) ≡ form schur y
    value = trans (form-split (- dot l y) y)
      (solve 3 (λ a t s → a :* ((:- t :+ t) :* (:- t :+ t)) :+ s := s) refl a (dot l y) (form schur y))

  -- L = [1 0; l L′], d = (a, d′).  The sign of a is not used.
  extend : Mat n → Mat (suc n)
  extend L fzero = 1ℚ ∷ (λ _ → 0ℚ)
  extend L (fsuc i) = l i ∷ L i

  extend-factors : (L : Mat n) (d : Fin n → ℚ) → Factors schur L d → Factors G (extend L) (a ∷ d)
  extend-factors L d factors = eq
    where
    vanishing : ∀ (w : Fin n → ℚ) → sum (λ j → 0ℚ * d j * w j) ≡ 0ℚ
    vanishing w = sum-all-zero (λ j → 0ℚ * d j * w j)
      (λ j → trans (cong (_* w j) (*-zeroˡ (d j))) (*-zeroˡ (w j)))
    top : ∀ q (w : Fin n → ℚ) → 1ℚ * a * q + sum (λ j → 0ℚ * d j * w j) ≡ a * q
    top q w = trans (cong₂ _+_ (cong (_* q) (*-identityˡ a)) (vanishing w)) (+-identityʳ (a * q))
    eq : Factors G (extend L) (a ∷ d)
    eq fzero fzero = trans corner (sym (trans (top 1ℚ (λ _ → 0ℚ)) (*-identityʳ a)))
    eq fzero (fsuc k) = trans (row k) (sym (top (l k) (L k)))
    eq (fsuc i) fzero = trans (column i) (sym (trans (cong₂ _+_
      (trans (*-identityʳ (l i * a)) (*-comm (l i) a))
      (sum-all-zero (λ j → L i j * d j * 0ℚ) (λ j → *-zeroʳ (L i j * d j)))) (+-identityʳ (a * l i))))
    eq (fsuc i) (fsuc k) = trans
      (solve 4 (λ c a p q → c := p :* a :* q :+ (c :- a :* (p :* q))) refl (G (fsuc i) (fsuc k)) a (l i) (l k))
      (cong (l i * a * l k +_) (factors i k))

  lift-factorization : 0ℚ ≤ a → Factorization schur → Factorization G
  lift-factorization a≥0 F = record { L = extend L ; d = a ∷ d ; d-nonneg = nonneg ; factors = extend-factors L d factors }
    where
    open Factorization F
    nonneg : ∀ j → 0ℚ ≤ (a ∷ d) j
    nonneg fzero = a≥0
    nonneg (fsuc j) = d-nonneg j

  lift : 0ℚ ≤ a → Decision schur → Decision G
  lift a≥0 (inj₁ F) = inj₁ (lift-factorization a≥0 F)
  lift a≥0 (inj₂ N) = inj₂ (lift-negative N)

------------------------------------------------------------------------
-- A zero pivot with a nonzero entry b = G 0 j in its row.

zero-pivot-negative : (G : Mat (suc n)) → Symmetric G → G fzero fzero ≡ 0ℚ →
  (j : Fin (suc n)) → G fzero j ≢ 0ℚ → NegativeVector G
zero-pivot-negative G s a≡0 j b≢0 with G j j <? 0ℚ
... | yes d<0 = record { vector = I j ; form<0 = subst (_< 0ℚ) (sym (bil-basis G j j)) d<0 }
... | no d≮0 = record
  { vector = radical-test (I fzero) (I j)
  ; form<0 = radical-neg (I fzero) (I j)
      (trans (bil-basis G fzero fzero) a≡0)
      (λ e → b≢0 (trans (sym (bil-basis G fzero j)) e))
      (subst (0ℚ ≤_) (sym (bil-basis G j j)) (≮⇒≥ d≮0))
  }
  where open MatrixForm G s using (radical-test; radical-neg)

------------------------------------------------------------------------
-- The decision procedure.

decide : (G : Mat n) → Symmetric G → Decision G
decide {zero} G s = inj₁ record { L = λ () ; d = λ () ; d-nonneg = λ () ; factors = λ () }
decide {suc n} G s with <-cmp (G fzero fzero) 0ℚ
... | tri< a<0 _ _ = inj₂ record
  { vector = I fzero ; form<0 = subst (_< 0ℚ) (sym (bil-basis G fzero fzero)) a<0 }
... | tri≈ _ a≡0 _ with any? (λ k → ¬? (G fzero (fsuc k) ≟ 0ℚ))
...   | yes (k , b≢0) = inj₂ (zero-pivot-negative G s a≡0 (fsuc k) b≢0)
...   | no none = P.lift ≤-refl (decide P.schur P.schur-sym)
  where
  zero-row : ∀ k → G fzero (fsuc k) ≡ 0ℚ * 0ℚ
  zero-row k with G fzero (fsuc k) ≟ 0ℚ
  ... | yes e = e
  ... | no ne = ⊥-elim (none (k , ne))
  module P = Pivot G s 0ℚ (λ _ → 0ℚ) a≡0 zero-row
decide {suc n} G s | tri> _ _ a>0 = P.lift (<⇒≤ a>0) (decide P.schur P.schur-sym)
  where
  a = G fzero fzero
  instance
    a≢0 : NonZero a
    a≢0 = >-nonZero a>0
  multiplier : Fin n → ℚ
  multiplier k = G fzero (fsuc k) * 1/ a
  row : ∀ k → G fzero (fsuc k) ≡ a * multiplier k
  row k = sym (trans (cong (a *_) (*-comm (G fzero (fsuc k)) (1/ a)))
    (trans (sym (*-assoc a (1/ a) (G fzero (fsuc k))))
      (trans (cong (_* G fzero (fsuc k)) (*-inverseʳ a)) (*-identityˡ (G fzero (fsuc k))))))
  module P = Pivot G s a multiplier refl row

psd-factorize : (G : Mat n) → Symmetric G → (∀ x → 0ℚ ≤ form G x) → Factorization G
psd-factorize G s psd with decide G s
... | inj₁ F = F
... | inj₂ N = ⊥-elim (<-irrefl refl (<-≤-trans (NegativeVector.form<0 N) (psd (NegativeVector.vector N))))
