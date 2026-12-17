{-# OPTIONS --safe --without-K #-}
-- Every k-row by k-column compression is divisible by the first
-- k Smith factors. We pad the diagonal with zeros beyond its rank.
module Integer.SmithPrefix where

open import Data.Nat.Base as N using (ℕ; suc; zero; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-refl; ∣-trans; ∣n⇒∣m*n; ∣m⇒∣m*n; *-monoʳ-∣; *-monoˡ-∣)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Determinant Z.+-*-commutativeRing using (box; term; det; D)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (Increasing; increasing?; ε)
open import Matrix.CauchyBinet Z.+-*-commutativeRing using (cauchy-binet; restrict; increasing-weight)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; ∣-sum)

private
  variable m n k r : ℕ

factor : {A : Matrix m n} → Smith A → ℕ → ℕ
factor (pivot d B e dv s) zero = suc d
factor (pivot d B e dv s) (suc i) = factor s i
factor _ _ = 0

product : (ℕ → ℕ) → ℕ → ℕ
product g zero = 1
product g (suc k) = g 0 N.* product (λ i → g (suc i)) k

prefix : {A : Matrix m n} → Smith A → ℕ → ℕ
prefix s = product (factor s)

private
  dz : ∀ d → d ∣ + 0
  dz d = divides (+ 0) (sym (Z.*-zeroˡ d))

  row : {A : Matrix m n} (s : Smith A) (i : ℕ) (u : Fin m) → i ≤ toℕ u →
    ∀ j → + factor s i ∣ A u j
  row (no-rows _) i ()
  row (no-cols _) i u h ()
  row (zeros A e) i u h j = subst (+ 0 ∣_) (sym (e u j)) (dz _)
  row (pivot d B e dv s) zero zero h zero = subst (+ suc d ∣_) (sym (e zero zero)) ∣-refl
  row (pivot d B e dv s) zero zero h (suc j) = subst (+ suc d ∣_) (sym (e zero (suc j))) (dz _)
  row (pivot d B e dv s) i (suc u) h zero = subst (+ factor (pivot d B e dv s) i ∣_) (sym (e (suc u) zero)) (dz _)
  row (pivot d B e dv s) zero (suc u) h (suc j) = subst (_ ∣_) (sym (e (suc u) (suc j))) (dv u j)
  row (pivot d B e dv s) (suc i) (suc u) (s≤s h) (suc j) =
    subst (_ ∣_) (sym (e (suc u) (suc j))) (row s i u h j)

  weaken : ∀ {i j} (v : Vec (Fin m) r) → i ≤ j → Increasing j v → Increasing i v
  weaken [] h e = e
  weaken (u ∷ v) h (p , q) = NP.≤-trans h p , q

  terms : {A : Matrix m n} (s : Smith A) (R : Matrix n k) (i : ℕ)
    (g : ℕ → ℕ) → (∀ l → g l ≡ factor s (l N.+ i)) →
    (v : Vec (Fin m) r) → Increasing i v → (w : Vec (Fin k) r) →
    + product g r ∣ term (map (A · R) v) w
  terms s R i g h [] inc [] = ∣-refl
  terms {r = suc r} {A = A} s R i g h (u ∷ v) (p , q) (j ∷ w) =
    subst (_∣ term (map (A · R) (u ∷ v)) (j ∷ w)) (sym (Z.pos-* (g 0) (product (λ l → g (suc l)) r)))
      (∣-trans (*-monoˡ-∣ _ entry) (*-monoʳ-∣ ((A · R) u j) (terms s R (suc i) (λ l → g (suc l))
        (λ l → trans (h (suc l)) (cong (factor s) (sym (NP.+-suc l i)))) v (weaken v (s≤s p) q) w)))
    where
    entry : + g 0 ∣ (A · R) u j
    entry = subst (λ d → + d ∣ _) (sym (h 0))
      (∣-sum _ _ λ l → ∣m⇒∣m*n (R l j) (row s i u p l))

-- Variable word length also covers the inner determinant expansion.
box-div : ∀ {m n} h (f : Vec (Fin m) n → ℤ) → (∀ v → h ∣ f v) → h ∣ box f
box-div {n = zero} h f e = e []
box-div {n = suc n} h f e = ∣-sum h _ λ i → box-div h (λ v → f (i ∷ v)) (λ v → e (i ∷ v))

compression : {A : Matrix m n} (s : Smith A) (L : Matrix k m) (R : Matrix n k) →
  + prefix s k ∣ det (L · (A · R))
compression {m} {n} {k} {A} s L R = subst (_ ∣_) (sym expansion) (box-div _ f each)
  where
  B = A · R
  f : Vec (Fin m) k → ℤ
  f v = increasing-weight v * (D (map B v) * D (map (restrict v) (tabulate L)))
  expansion : det (L · B) ≡ box f
  expansion = trans (cong D (tabulate-∘ (λ row j → sum (λ l → row l * B l j)) L))
    (cauchy-binet (tabulate L) B)
  each : ∀ v → + prefix s k ∣ f v
  each v with increasing? 0 v
  ... | no _ = dz _
  ... | yes inc = ∣n⇒∣m*n (+ 1) (∣m⇒∣m*n _ (box-div _ (λ w → ε w * term (map B v) w)
    (λ w → ∣n⇒∣m*n (ε w) (terms s R 0 (factor s) (λ l → cong (factor s) (sym (NP.+-identityʳ l))) v inc w))))
