{-# OPTIONS --safe --without-K #-}
-- Count output classes by exhibiting one input for each class.
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
module Arithmetic.MatrixImage (q : ℤ) where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Product.Base using (∃; _,_; uncurry)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Corner Z.+-*-commutativeRing using (corner)
open import Matrix.Equivalence Z.+-*-commutativeRing using (Equivalent; right-factor; right-invertible; inverse; left-factor)
open import Arithmetic.ModularFibre q
open import Arithmetic.ScalarImage using (rep; Period; module Image)

record Count {m n} (A : Matrix m n) (h : ℕ) : Set where
  constructor count
  field
    input : Fin h → Matrix n 1
    covers : ∀ X → ∃ λ i → A · X ≈ A · input i
    unique : ∀ i j → A · input i ≈ A · input j → i ≡ j

zero-count : ∀ {m n} {A : Matrix m n} → A ≋ O → Count A 1
zero-count {n = n} {A} e = count (λ _ → O) (λ X → zero , O , proof X) (λ { zero zero _ → refl })
  where
  proof : ∀ X → A · X ≋ (λ i j → (A · O) i j + q * + 0)
  proof X i j = trans (·-cong {B = X} e ≋-refl i j)
    (trans (sum-cong-≋ {n} (λ l → Z.*-zeroˡ (X l j)))
      (trans (sum-zero n) (sym (cong₂ _+_ (·-zeroʳ A i j) (Z.*-zeroʳ q)))))

transport : ∀ {m n h} {A D : Matrix m n} → Equivalent A D → Count D h → Count A h
transport {h = h} {A} {D} s (count f cover uniq) = count (λ i → V · f i) hit separate
  where
  open Transport s
  V = right-factor s
  U = left-factor s
  W = inverse (right-invertible s)
  hit : ∀ X → ∃ λ i → A · X ≈ A · (V · f i)
  hit X = let i , e = cover (W · X) in i ,
    replace {Y = A · (V · f i)} (·-cong {A = A} ≋-refl (from-to X)) ≋-refl
      (from-diagonal (W · X) (A · (V · f i)) (replace ≋-refl (square (f i)) e))
  separate : ∀ i j → A · (V · f i) ≈ A · (V · f j) → i ≡ j
  separate i j e = uniq i j (replace (≋-sym (square (f i))) (≋-sym (square (f j))) (multiply U e))

module Column where
  cons : ∀ {n} → ℤ → Matrix n 1 → Matrix (N.suc n) 1
  cons x X zero j = x
  cons x X (suc i) j = X i j

  tail : ∀ {n} → Matrix (N.suc n) 1 → Matrix n 1
  tail X i = X (suc i)

  restore : ∀ a b → a ≡ b + (a - b)
  restore = solve-∀

  join : ∀ {n x y} {X Y : Matrix n 1} → q ∣ (x - y) → X ≈ Y → cons x X ≈ cons y Y
  join {x = x} {y} (divides z e) (W , w) = cons z W , λ where
    zero j → trans (restore x y) (cong (λ t → y + t) (trans e (Z.*-comm z q)))
    (suc i) j → w i j

  first : ∀ {n x y} {X Y : Matrix n 1} → cons x X ≈ cons y Y → q ∣ (x - y)
  first {x = x} {y} (W , w) = divides (W zero zero)
    (trans (cong (_- y) (w zero zero)) (drop y q (W zero zero)))
    where
    drop : ∀ a b c → a + b * c - a ≡ c * b
    drop = solve-∀

  expand : ∀ {n} (X : Matrix (N.suc n) 1) → X ≋ cons (X zero zero) (tail X)
  expand X zero zero = refl
  expand X (suc i) j = refl

open Column

module Block {m n} {A : Matrix (N.suc m) (N.suc n)}
  (d : ℤ) (D : Matrix m n) (e : A ≋ corner d D) where
  out : Matrix (N.suc n) 1 → Matrix (N.suc m) 1
  out X = cons (d * X zero zero) (D · tail X)

  split : ∀ X → A · X ≋ out X
  split X zero zero = trans (·-cong {B = X} e ≋-refl zero zero)
    (trans (cong (λ t → d * X zero zero + t) (trans (sum-cong-≋ {n} (λ l → Z.*-zeroˡ (X (suc l) zero)))
      (sum-zero n))) (Z.+-identityʳ _))
  split X (suc i) j = trans (·-cong {B = X} e ≋-refl (suc i) j)
    (trans (cong (_+ (D · tail X) i j) (Z.*-zeroˡ (X zero j))) (Z.+-identityˡ _))

pivot-count : ∀ {m n h r} .{{nz : N.NonZero h}} {A : Matrix (N.suc m) (N.suc n)}
  (d : ℤ) (D : Matrix m n) → A ≋ corner d D → Period q d h → Count D r → Count A (h N.* r)
pivot-count {m} {n} {h} {r} {A = A} d D e period (count f cover uniq) =
  count g hit separate
  where
  module S = Image {d = d} period
  open Block d D e

  pair : Fin h → Fin r → Matrix (N.suc n) 1
  pair i j = cons (rep i) (f j)

  g : Fin (h N.* r) → Matrix (N.suc n) 1
  g i = uncurry pair (remQuot {h} r i)

  hit : ∀ X → ∃ λ i → A · X ≈ A · g i
  hit X = let i = S.index (X zero zero)
              j , t = cover (tail X)
          in combine i j , replace (≋-sym (split X))
            (≋-sym (≋-trans (split (g (combine i j))) (same i j)))
            (join (S.covers (X zero zero)) t)
    where
    same : ∀ i j → out (g (combine i j)) ≋ out (pair i j)
    same i j a b = cong (λ z → out (uncurry pair z) a b) (remQuot-combine i j)

  inject : ∀ i j u v → out (pair i j) ≈ out (pair u v) → combine i j ≡ combine u v
  inject i j u v (W , w) = cong₂ combine
    (S.unique i u (first {X = D · f j} {Y = D · f v} (W , w)))
    (uniq j v (tail W , λ a → w (suc a)))

  separate : ∀ i j → A · g i ≈ A · g j → i ≡ j
  separate i j p = trans (sym (combine-remQuot {h} r i))
    (trans (uncurry (λ a b → uncurry (inject a b) (remQuot {h} r j)) (remQuot {h} r i)
      (replace (split (g i)) (split (g j)) p)) (combine-remQuot {h} r j))
