{-# OPTIONS --safe --without-K #-}
module Integer.TwoError where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_; _-_; _≤_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m+n; ∣m⇒∣m*n; ∣n⇒∣m*n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (remQuot)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)
open import Relation.Nullary using (Dec)
private R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing
open import Matrix.Kronecker R
open import Matrix.Frobenius R

-- All matrices are numerators. Store the corrected approximation C.
-- G = C - A and L = Y - C are uniquely determined.
record Split {m n} (d : ℤ) (Y : Matrix m n) : Set where
  constructor split
  field
    A C : Matrix m n
    multiple : ∀ i j → d ∣ (C i j - A i j)

  G L : Matrix m n
  G i j = C i j - A i j
  L i j = Y i j - C i j

  private
    recover : ∀ a c y → y ≡ a + (c - a) + (y - c)
    recover = solve-∀

  decomposition : ∀ i j → Y i j ≡ A i j + G i j + L i j
  decomposition i j = recover (A i j) (C i j) (Y i j)

  -- Relative Frobenius tolerance u / (v + 1).
  Within : ℕ → ℕ → Set
  Within u v = + (suc v N.* suc v) * energy L ≤ + (u N.* u) * energy Y

  check : ∀ u v → Dec (Within u v)
  check u v = _ Z.≤? _

Dyadic : ∀ {m n} → ℕ → ℕ → Matrix m n → Set
Dyadic b q = Split (+ (2 N.^ (b N.+ suc q)))

private
  plus : ∀ a c b e → (c + e) - (a + b) ≡ (c - a) + (e - b)
  plus = solve-∀
  times : ∀ a c b e → c * e - a * b ≡ (c - a) * e + a * (e - b)
  times = solve-∀

open Split
add : ∀ {m n d} {Y Z : Matrix m n} → Split d Y → Split d Z →
  Split d (λ i j → Y i j + Z i j)
add {d = d} P Q = split (λ i j → A P i j + A Q i j) (λ i j → C P i j + C Q i j)
  (λ i j → subst (d ∣_) (sym (plus (A P i j) (C P i j) (A Q i j) (C Q i j)))
    (∣m∣n⇒∣m+n (multiple P i j) (multiple Q i j)))

tensor : ∀ {m n p q d} {Y : Matrix m n} {Z : Matrix p q} → Split d Y → Split d Z →
  Split d (Y ⊗ Z)
tensor {m} {n} {p = p} {q} {d} P Q = split (A P ⊗ A Q) (C P ⊗ C Q) proof
  where
  proof : ∀ i j → d ∣ ((C P ⊗ C Q) i j - (A P ⊗ A Q) i j)
  proof i j = subst (d ∣_) (sym (times (A P u v) (C P u v) (A Q k l) (C Q k l)))
    (∣m∣n⇒∣m+n (∣m⇒∣m*n (C Q k l) (multiple P u v)) (∣n⇒∣m*n (A P u v) (multiple Q k l)))
    where
    u = proj₁ (remQuot {m} p i)
    k = proj₂ (remQuot {m} p i)
    v = proj₁ (remQuot {n} q j)
    l = proj₂ (remQuot {n} q j)

amplify : ∀ {m n d} {Y : Matrix m n} → Split d Y → ∀ k → Split d (power k Y)
amplify {d = d} P zero = split (λ _ _ → + 1) (λ _ _ → + 1)
  (λ _ _ → divides (+ 0) (sym (Z.*-zeroˡ d)))
amplify P (suc k) = tensor P (amplify P k)
