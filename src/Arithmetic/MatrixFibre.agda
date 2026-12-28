{-# OPTIONS --safe --without-K #-}
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
module Arithmetic.MatrixFibre (q : ℤ) where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Product.Base using (∃; _,_; uncurry; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Corner Z.+-*-commutativeRing using (corner)
open import Matrix.Equivalence Z.+-*-commutativeRing using (Equivalent; right-factor; right-invertible; inverse; left-factor)
open import Arithmetic.ModularFibre q
open import Arithmetic.MatrixImage q using (module Column; module Block)
open Column
import Arithmetic.ScalarFibre as S

record Classes {n} (P : Matrix n 1 → Set) (r : ℕ) : Set where
  constructor classes
  field
    input : Fin r → Matrix n 1
    sound : ∀ i → P (input i)
    covers : ∀ Y → P Y → ∃ λ i → Y ≈ input i
    unique : ∀ i j → input i ≈ input j → i ≡ j

Fibre : ∀ {m n} → Matrix m n → Matrix n 1 → ℕ → Set
Fibre A X = Classes (λ Y → A · Y ≈ A · X)

extend : ∀ {n h r d x} {P : Matrix n 1 → Set} {Q : Matrix (N.suc n) 1 → Set} →
  (∀ Y → Q Y → q ∣ (d * Y zero zero - d * x) × P (tail Y)) →
  (∀ y Y → q ∣ (d * y - d * x) → P Y → Q (cons y Y)) →
  S.Fibre q d x h → Classes P r → Classes Q (h N.* r)
extend {n} {h} {r} {Q = Q} unpack pack (S.fibre f ok find inj) (classes g valid cover uniq) =
  classes input sound hit separate
  where
  pair : Fin h → Fin r → Matrix (N.suc n) 1
  pair i j = cons (f i) (g j)

  input : Fin (h N.* r) → Matrix (N.suc n) 1
  input i = uncurry pair (remQuot {h} r i)

  sound : ∀ i → Q (input i)
  sound i = uncurry (λ a b → pack (f a) (g b) (ok a) (valid b)) (remQuot {h} r i)

  hit : ∀ Y → Q Y → ∃ λ i → Y ≈ input i
  hit Y p = let u , v = unpack Y p
                i , a = find (Y zero zero) u
                j , b = cover (tail Y) v
            in combine i j , replace (≋-sym (expand Y)) (same i j) (join a b)
    where
    same : ∀ i j → pair i j ≋ input (combine i j)
    same i j l k = cong (λ z → uncurry pair z l k) (sym (remQuot-combine i j))

  inject : ∀ i j u v → pair i j ≈ pair u v → combine i j ≡ combine u v
  inject i j u v (W , w) = cong₂ combine
    (inj i u (first {X = g j} {Y = g v} (W , w)))
    (uniq j v (tail W , λ a → w (suc a)))

  separate : ∀ i j → input i ≈ input j → i ≡ j
  separate i j p = trans (sym (combine-remQuot {h} r i))
    (trans (uncurry (λ a b → uncurry (inject a b) (remQuot {h} r j)) (remQuot {h} r i) p)
      (combine-remQuot {h} r j))

pivot : ∀ {m n h r} {A : Matrix (N.suc m) (N.suc n)} (d : ℤ) (D : Matrix m n)
  (X : Matrix (N.suc n) 1) → A ≋ corner d D → S.Fibre q d (X zero zero) h →
  Fibre D (tail X) r → Fibre A X (h N.* r)
pivot {A = A} d D X e = extend {d = d} {x = X zero zero} unpack pack
  where
  open Block d D e
  unpack : ∀ Y → A · Y ≈ A · X → q ∣ (d * Y zero zero - d * X zero zero) × (D · tail Y ≈ D · tail X)
  unpack Y p = let W , w = replace (split Y) (split X) p in
    first {X = D · tail Y} {Y = D · tail X} (W , w) , tail W , (λ i → w (suc i))
  pack : ∀ y Y → q ∣ (d * y - d * X zero zero) → D · Y ≈ D · tail X → A · cons y Y ≈ A · X
  pack y Y a b = replace (≋-sym (split (cons y Y))) (≋-sym (split X)) (join a b)

private
  zero-equal : ∀ {a b} (C : Matrix a b) → C ≋ O → ∀ (Y Z′ : Matrix b 1) → C · Y ≈ C · Z′
  zero-equal {b = b} C z Y Z′ = replace (≋-sym (vanish Y)) (≋-sym (vanish Z′))
    (O , λ i j → sym (cong₂ _+_ {x = + 0} refl (Z.*-zeroʳ q)))
    where
    vanish : ∀ (W : Matrix b 1) → C · W ≋ O
    vanish W i j = trans (·-cong {B = W} z ≋-refl i j)
      (trans (sum-cong-≋ (λ l → Z.*-zeroˡ (W l j))) (sum-zero b))

-- A zero block imposes no conditions on the remaining input coordinates.
zero-block : ∀ {m n r} {A : Matrix m n} (X : Matrix n 1) → A ≋ O →
  (∀ x → S.Fibre q (+ 0) x r) → Fibre A X (r N.^ n)
zero-block {n = N.zero} X e free = classes (λ _ → X) (λ _ → zero-equal _ e X X)
  (λ Y _ → zero , O , (λ ())) (λ { zero zero _ → refl })
zero-block {n = N.suc n} {r} {A} X e free =
  extend {d = + 0} {x = X zero zero} {P = λ Y → B · Y ≈ B · tail X}
    (λ Y _ → divides (+ 0) refl , zero-equal B ≋-refl (tail Y) (tail X))
    (λ y Y _ _ → zero-equal A e (cons y Y) X) (free (X zero zero))
    (zero-block {A = B} (tail X) ≋-refl free)
  where
  B : Matrix 0 n
  B = O

transport : ∀ {m n r} {A D : Matrix m n} (s : Equivalent A D) (X : Matrix n 1) →
  Fibre D (inverse (right-invertible s) · X) r → Fibre A X r
transport {A = A} {D} s X (classes f ok cover uniq) = classes (λ i → V · f i) sound hit separate
  where
  open Transport s
  V = right-factor s
  W = inverse (right-invertible s)
  U = left-factor s
  target : D · (W · X) ≋ U · (A · X)
  target = ≋-trans (square (W · X)) (·-cong {A = U} ≋-refl (·-cong {A = A} ≋-refl (from-to X)))
  sound : ∀ i → A · (V · f i) ≈ A · X
  sound i = from-diagonal (f i) (A · X)
    (replace ≋-refl target (ok i))
  hit : ∀ Y → A · Y ≈ A · X → ∃ λ i → Y ≈ V · f i
  hit Y p = let i , t = cover (W · Y) (replace ≋-refl (≋-sym target) (to-diagonal Y (A · X) p))
            in i , replace {Y = V · f i} (from-to Y) ≋-refl (multiply V t)
  separate : ∀ i j → V · f i ≈ V · f j → i ≡ j
  separate i j p = uniq i j (cancel (right-invertible s) {f i} {f j} p)
