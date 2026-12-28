{-# OPTIONS --safe --without-K #-}
-- Completion of a primitive integer matrix to a unimodular matrix.
--
-- Problem.  The columns of C : ℤ^(q+k) × q are q vectors that should be part of a ℤ-basis of ℤ^(q+k).
-- A necessary condition is an integral left inverse L·C = I (the columns span a saturated
-- sublattice).  The condition is also sufficient: there are k further columns E such that the
-- square matrix [C | E] is invertible over ℤ, hence has determinant ±1.
--
-- Proof.  Smith normal form gives U·C·V = D with U, V invertible.  A left inverse of C gives
-- L′·D = I for L′ = V⁻¹·L·U⁻¹.  A Smith matrix with a left inverse is the truncated identity
-- (`tall-identity`): the first pivot d+1 satisfies (d+1)·L′₀₀ = 1, so d = 0, and the remaining
-- block has the left inverse obtained by deleting the first row and column of L′.  Then
-- U·(C·V) = [I; 0], so [C·V | U⁻¹·e₂] = U⁻¹ is invertible, where e₂ are the last k columns of I,
-- and [C | U⁻¹·e₂] = [C·V | U⁻¹·e₂]·diag(V⁻¹, I).
--
-- Reference: M. Newman, Integral Matrices, Academic Press 1972, Ch. II (Smith normal form).
-- The completion of a primitive vector to a unimodular matrix is the case q = 1.
module Arithmetic.UnimodularCompletion where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing
  using (Invertible; inverse; left; right; invertible-I; invertible-·; invertible-cong
        ; Equivalent; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Matrix.Corner ZP.+-*-commutativeRing using (corner; corner-cong)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (hcat; vcat; ·-hcat; hcat-vcat; hcat-⊞; hcat-cong; hcat-eta; lcols; rcols)
open import Matrix.BlockDiagonal ZP.+-*-commutativeRing using (bd; bd-invertible)
open import Matrix.IdentityBlocks (CommutativeRing.semiring ZP.+-*-commutativeRing) using (I-same)
open import Matrix.Addition (CommutativeRing.semiring ZP.+-*-commutativeRing) using (_⊞_)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import Arithmetic.SmithDeterminant using (unit)

------------------------------------------------------------------------
-- A Smith matrix with a left inverse is the truncated identity.

-- The m × n matrix with 1 on the diagonal and 0 elsewhere.
Ie : ∀ {m n} → Matrix m n
Ie zero zero = + 1
Ie zero (suc j) = + 0
Ie (suc i) zero = + 0
Ie (suc i) (suc j) = Ie i j

private
  sum-of-zeros : ∀ {k} (f : Fin k → ℤ) → (∀ l → f l ≡ + 0) → sum f ≡ + 0
  sum-of-zeros {k} f z = trans (sum-cong-≋ {k} z) (sum-zero k)

  -- Entries of L·corner x D′.
  first-col : ∀ {m n} (L : Matrix (ℕ.suc n) (ℕ.suc m)) x (D′ : Matrix m n) i →
    (L · corner x D′) i zero ≡ L i zero ℤ.* x
  first-col {m} L x D′ i = trans (cong (λ z → (L i zero ℤ.* x) ℤ.+ z) (sum-of-zeros _ (λ l → ZP.*-zeroʳ (L i (suc l)))))
    (ZP.+-identityʳ _)

  rest : ∀ {m n} (L : Matrix (ℕ.suc n) (ℕ.suc m)) x (D′ : Matrix m n) i j →
    (L · corner x D′) i (suc j) ≡ sum (λ l → L i (suc l) ℤ.* D′ l j)
  rest L x D′ i j = trans (cong (λ z → z ℤ.+ sum (λ l → L i (suc l) ℤ.* D′ l j)) (ZP.*-zeroʳ (L i zero))) (ZP.+-identityˡ _)

  suc-d≡1 : ∀ d → (+ ℕ.suc d) ≡ + 1 → d ≡ 0
  suc-d≡1 d p with E.cong ℤ.∣_∣ p
  ... | refl = refl

tall-identity : ∀ {m n} {D : Matrix m n} → Smith D → (L : Matrix n m) → L · D ≋ I → D ≋ Ie
tall-identity (no-rows _) L e ()
tall-identity (no-cols _) L e i ()
tall-identity {D = D} (zeros _ z) L e i j = ⊥-elim (one≢zero
  (trans (sym (I-same j)) (trans (sym (e j j)) (sum-of-zeros (λ l → L j l ℤ.* D l j) (λ l → trans (cong (λ y → L j l ℤ.* y) (z l j)) (ZP.*-zeroʳ (L j l)))))))
  where one≢zero : + 1 ≡ + 0 → _
        one≢zero ()
tall-identity {D = A} (pivot {m} {n} d D′ eq div S) L e = ≋-trans eq (≋-trans (corner-cong d≡ inner) ie-corner)
  where
  e′ : L · corner (+ ℕ.suc d) D′ ≋ I
  e′ = ≋-trans (≋-sym (·-cong {A = L} ≋-refl eq)) e
  h : L zero zero ℤ.* + ℕ.suc d ≡ + 1
  h = trans (sym (first-col L (+ ℕ.suc d) D′ zero)) (e′ zero zero)
  d≡ : + ℕ.suc d ≡ + 1
  d≡ with unit (+ ℕ.suc d) (L zero zero) (trans (ZP.*-comm (+ ℕ.suc d) (L zero zero)) h)
  ... | inj₁ p = p
  ... | inj₂ ()
  L″ : Matrix n m
  L″ i l = L (suc i) (suc l)
  e″ : L″ · D′ ≋ I
  e″ i j = trans (sym (rest L (+ ℕ.suc d) D′ (suc i) j)) (e′ (suc i) (suc j))
  inner = tall-identity S L″ e″
  ie-corner : corner (+ 1) (Ie {m} {n}) ≋ Ie
  ie-corner zero zero = refl
  ie-corner zero (suc j) = refl
  ie-corner (suc i) zero = refl
  ie-corner (suc i) (suc j) = refl

-- Ie is the first q columns of the identity.
Ie-lcols : ∀ q k → Ie {q ℕ.+ k} {q} ≋ lcols q k I
Ie-lcols ℕ.zero k i ()
Ie-lcols (ℕ.suc q) k zero zero = refl
Ie-lcols (ℕ.suc q) k zero (suc j) = refl
Ie-lcols (ℕ.suc q) k (suc i) zero = refl
Ie-lcols (ℕ.suc q) k (suc i) (suc j) = Ie-lcols q k i j

------------------------------------------------------------------------
-- Products with block-diagonal matrices

hcat-bd : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) (P : Matrix p p) (Q : Matrix q q) →
  hcat A B · bd P Q ≋ hcat (A · P) (B · Q)
hcat-bd {p = p} {q} A B P Q =
  ≋-trans (hcat-vcat A B (hcat P O) (hcat O Q))
    (≋-trans (λ i j → cong₂ ℤ._+_ (·-hcat A P O i j) (·-hcat B O Q i j))
      (≋-trans (hcat-⊞ (A · P) (B · O) (A · O) (B · Q))
        (hcat-cong (λ i j → trans (cong (λ z → (A · P) i j ℤ.+ z) (·-zeroʳ B i j)) (ZP.+-identityʳ _))
                   (λ i j → trans (cong (λ z → z ℤ.+ (B · Q) i j) (·-zeroʳ A i j)) (ZP.+-identityˡ _)))))

------------------------------------------------------------------------
-- The completion

-- Cancellation of an invertible factor.
cancel-left : ∀ {n k} {U : Matrix n n} (u : Invertible U) (X : Matrix n k) → inverse u · (U · X) ≋ X
cancel-left {U = U} u X = ≋-trans (≋-sym (·-assoc (inverse u) U X)) (≋-trans (·-cong (left u) ≋-refl) (·-identityˡ X))

flip-invertible : ∀ {n} {U : Matrix n n} (u : Invertible U) → Invertible (inverse u)
flip-invertible {U = U} u = record { inverse = U ; left = right u ; right = left u }

-- An integer matrix with an integral left inverse extends by k columns to an invertible matrix.
completion : ∀ {q k} (C : Matrix (q ℕ.+ k) q) (L : Matrix q (q ℕ.+ k)) → L · C ≋ I →
  ∃ λ (E : Matrix (q ℕ.+ k) k) → Invertible (hcat C E)
completion {q} {k} C L e = E , T-invertible
  where
  s = smith C
  D = Result.D s
  eqv = Result.equivalent s
  U = left-factor eqv
  V = right-factor eqv
  u = left-invertible eqv
  v = right-invertible eqv
  U⁻ = inverse u
  V⁻ = inverse v
  C′ = C · V

  UC′ : U · C′ ≋ D
  UC′ = ≋-trans (≋-sym (·-assoc U C V)) (certificate eqv)

  -- L′·D = V⁻·(L·U⁻·D) = V⁻·(L·C′) = V⁻·V = I.
  L′ : Matrix q (q ℕ.+ k)
  L′ = V⁻ · (L · U⁻)
  LD : L′ · D ≋ I
  LD = ≋-trans (·-cong {A = L′} ≋-refl (≋-sym UC′))
    (≋-trans (·-assoc V⁻ (L · U⁻) (U · C′))
      (≋-trans (·-cong {A = V⁻} ≋-refl
        (≋-trans (·-assoc L U⁻ (U · C′))
          (≋-trans (·-cong {A = L} ≋-refl (cancel-left u C′))
            (≋-trans (≋-sym (·-assoc L C V))
              (≋-trans (·-cong {B = V} e ≋-refl) (·-identityˡ V))))))
        (left v)))

  D≡Ie : D ≋ lcols q k I
  D≡Ie = ≋-trans (tall-identity (Result.normal s) L′ LD) (Ie-lcols q k)

  E : Matrix (q ℕ.+ k) k
  E = U⁻ · rcols q k I

  C′≡ : C′ ≋ U⁻ · lcols q k I
  C′≡ = ≋-sym (≋-trans (·-cong {A = U⁻} ≋-refl (≋-sym D≡Ie))
    (≋-trans (·-cong {A = U⁻} ≋-refl (≋-sym UC′)) (cancel-left u C′)))

  T′ : hcat C′ E ≋ U⁻
  T′ = ≋-trans (hcat-cong C′≡ (≋-refl {A = E}))
    (≋-trans (≋-sym (·-hcat U⁻ (lcols q k I) (rcols q k I)))
      (≋-trans (·-cong {A = U⁻} ≋-refl (≋-sym (hcat-eta q k I))) (·-identityʳ U⁻)))

  T′-invertible : Invertible (hcat C′ E)
  T′-invertible = invertible-cong (≋-sym T′) (flip-invertible u)

  C≡ : C ≋ C′ · V⁻
  C≡ = ≋-sym (≋-trans (·-assoc C V V⁻) (≋-trans (·-cong {A = C} ≋-refl (right v)) (·-identityʳ C)))

  T : hcat C E ≋ hcat C′ E · bd V⁻ I
  T = ≋-sym (≋-trans (hcat-bd C′ E V⁻ I) (hcat-cong (≋-sym C≡) (·-identityʳ E)))

  T-invertible : Invertible (hcat C E)
  T-invertible = invertible-cong (≋-sym T) (invertible-· T′-invertible (bd-invertible (flip-invertible v) invertible-I))
