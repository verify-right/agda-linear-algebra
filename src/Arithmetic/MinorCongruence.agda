{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Proposition 5.1(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=19
-- Smith reduction of the approximant makes its trailing columns zero.
module Arithmetic.MinorCongruence where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_; _-_; -_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣-refl; ∣m∣n⇒∣m+n; ∣n⇒∣m*n; ∣m⇒∣m*n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
private
  R = Z.+-*-commutativeRing
  S = CommutativeRing.semiring R
open import Matrix.Base S
open import Matrix.Determinant R using (det; det-mul; det-cong; ∏)
open import Matrix.QuotientRelation R using (_⊞_; ·-distribˡ)
open import Matrix.Equivalence R using (Equivalent; eq-sym; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Algebra.Properties.Semiring.Sum S using (∑-distrib-+)
open import Matrix.DivisibilityBudget R using (_^_; ^-∣)
open import Integer.ColumnBudget using (columns)
open import Integer.Smith using (Smith; Result; zeros; no-rows; no-cols; pivot; ∣-sandwich; smith)
open import Arithmetic.Saturation using (pivots)

private
  factors : ∀ {n} → ℤ → ℕ → Fin n → ℤ
  factors d zero j = d
  factors d (suc r) zero = + 1
  factors d (suc r) (suc j) = factors d r j

  product : ∀ n d r → ∏ {n} (factors d r) ≡ d ^ (n ∸ r)
  product zero d zero = refl
  product zero d (suc r) = refl
  product (suc n) d zero = cong (d *_) (product n d zero)
  product (suc n) d (suc r) = trans (Z.*-identityˡ _) (product n d r)

  one : ∀ x → + 1 ∣ x
  one x = divides x (sym (Z.*-identityʳ x))

  trailing : ∀ {m n} {D : Matrix m n} (s : Smith D) d i j →
    factors d (pivots s) j ∣ D i j
  trailing (no-rows _) d () j
  trailing (no-cols _) d i ()
  trailing (zeros A z) d i j = divides (+ 0) (trans (z i j) (sym (Z.*-zeroˡ d)))
  trailing {D = D} (pivot _ _ _ _ _) d i zero = one (D i zero)
  trailing (pivot _ _ e _ s) d zero (suc j) =
    divides (+ 0) (trans (e zero (suc j)) (sym (Z.*-zeroˡ (factors d (pivots s) j))))
  trailing (pivot _ _ e _ s) d (suc i) (suc j) =
    subst (factors d (pivots s) j ∣_) (sym (e (suc i) (suc j))) (trailing s d i j)

  factor-divides : ∀ {n} d r (j : Fin n) → factors d r j ∣ d
  factor-divides d zero j = ∣-refl
  factor-divides d (suc r) zero = one d
  factor-divides d (suc r) (suc j) = factor-divides d r j

  recover : ∀ {n} {A B : Matrix n n} {d} → Equivalent A B → d ∣ det B → d ∣ det A
  recover {B = B} e h = subst (_ ∣_) (det-cong (certificate f))
    (subst (_ ∣_) (sym (det-mul (L · B) V))
      (∣m⇒∣m*n (det V) (subst (_ ∣_) (sym (det-mul L B)) (∣n⇒∣m*n (det L) h))))
    where
    f = eq-sym e
    L = left-factor f
    V = right-factor f

  distribute : ∀ {n} (A B V : Matrix n n) → (A ⊞ B) · V ≋ A · V ⊞ B · V
  distribute {n} A B V i j = trans
    (sum-cong-≋ {n} (λ l → Z.*-distribʳ-+ (V l j) (A i l) (B i l)))
    (∑-distrib-+ {n} _ _)

-- X is given as B + E with an entrywise divisible error E.
square : ∀ {n} (B E : Matrix n n) (s : Result B) d →
  (∀ i j → d ∣ E i j) → d ^ (n ∸ pivots (Result.normal s)) ∣ det (B ⊞ E)
square {n} B E s d h = recover e
  (subst (_∣ det Y) (product n d r) (columns Y (factors d r) local))
  where
  open Result s
  r = pivots normal
  U = left-factor equivalent
  V = right-factor equivalent
  Y = U · (B ⊞ E) · V
  e : Equivalent (B ⊞ E) Y
  e = record { left-factor = U ; right-factor = V
             ; left-invertible = left-invertible equivalent
             ; right-invertible = right-invertible equivalent
             ; certificate = ≋-refl }
  split : Y ≋ D ⊞ (U · E · V)
  split i j = trans (·-cong {B = V} (·-distribˡ U B E) ≋-refl i j)
    (trans (distribute (U · B) (U · E) V i j)
      (cong (_+ (U · E · V) i j) (certificate equivalent i j)))
  local : ∀ i j → factors d r j ∣ Y i j
  local i j = subst (factors d r j ∣_) (sym (split i j))
    (∣m∣n⇒∣m+n (trailing normal d i j)
      (∣-trans (factor-divides d r j) (∣-sandwich d U E V h i j)))

open import Data.Product.Base using (_,_)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank)
open import Arithmetic.SmithMinor using (module Certificate)

private
  slice-rank : ∀ {m n k r} (B : Matrix m n) (i : Fin k → Fin m) (j : Fin k → Fin n)
    (s : Result (λ a b → B (i a) (j b))) →
    Rank (λ a b → ι (B a b)) r → pivots (Result.normal s) ≤ r
  slice-rank B i j s rankB with Rank.witness (smith-rank s)
  ... | u , v , nz = Rank.maximal rankB (λ a → i (u a)) (λ b → j (v b)) nz

  weaken : ∀ d {a b} → a ≤ b → d ^ a ∣ d ^ b
  weaken d le with ^-∣ d le
  ... | q , eq = divides q eq

minor : ∀ {m n r k} (B E : Matrix m n) d →
  Rank (λ a b → ι (B a b)) r → (∀ a b → d ∣ E a b) →
  (i : Fin k → Fin m) (j : Fin k → Fin n) →
  d ^ (k ∸ r) ∣ det (λ a b → (B ⊞ E) (i a) (j b))
minor {k = k} B E d rankB h i j = ∣-trans
  (weaken d (N.∸-monoʳ-≤ k (slice-rank B i j s rankB)))
  (square C (λ a b → E (i a) (j b)) s d (λ a b → h (i a) (j b)))
  where
  C : Matrix k k
  C a b = B (i a) (j b)
  s : Result C
  s = smith C

private
  restore : ∀ b x → b + (x - b) ≡ x
  restore b x = trans (Z.+-comm b (x - b))
    (trans (Z.+-assoc x (- b) b)
      (trans (cong (λ y → x + y) (Z.+-inverseˡ b)) (Z.+-identityʳ x)))

-- Pointwise congruence, with no supplied decomposition of X.
minor-divisor : ∀ {m n r k} (X B : Matrix m n) d →
  Rank (λ a b → ι (B a b)) r → (∀ a b → d ∣ X a b - B a b) →
  (i : Fin k → Fin m) (j : Fin k → Fin n) →
  d ^ (k ∸ r) ∣ det (λ a b → X (i a) (j b))
minor-divisor {r = r} {k} X B d rankB h i j =
  subst (d ^ (k ∸ r) ∣_)
    (det-cong (λ a b → restore (B (i a) (j b)) (X (i a) (j b))))
    (minor B (λ a b → X a b - B a b) d rankB h i j)

-- Fix X and its Smith certificate once. Each modulus may use a different B.
index-divisor : ∀ {m n r} {X : Matrix m n} (s : Result X) (B : Matrix m n) d →
  Rank (λ a b → ι (B a b)) r → (∀ a b → d ∣ X a b - B a b) →
  d ^ (Certificate.r s ∸ r) ∣ + (Certificate.d s)
index-divisor {X = X} s B d rankB h =
  Certificate.greatest s _ (minor-divisor X B d rankB h)
