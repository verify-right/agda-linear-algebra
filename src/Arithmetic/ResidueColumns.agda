{-# OPTIONS --safe --without-K #-}
-- Additive groups of columns modulo a positive integer.
open import Data.Nat.Base using (ℕ; NonZero; _^_)
module Arithmetic.ResidueColumns (q : ℕ) .{{nz : NonZero q}} where

open import Data.Integer.Base using (+_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; refl)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup; Group)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Arithmetic.MatrixIndex using (columns; module C; action)
open import Arithmetic.ModularFibre (+ q) using (_≈_; multiply)
import Arithmetic.MatrixFibre (+ q) as F
import Arithmetic.ScalarFibre as S
open import Data.Integer.Divisibility.Signed using (divides; ∣ᵤ⇒∣)
import Data.Nat.Divisibility as D
open import Data.Integer.Base using (∣_∣; _-_)
open import Function.Bundles using (mk⇔)
open import Group.ExactIndex using (Order; order)
import Group.ImageQuotient

private
  multiples : ∀ n → GroupHomomorphism (C.rawGroup n) (C.rawGroup n)
  multiples n = record
    { ⟦_⟧ = λ X i j → + q * X i j
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ e i j → cong (+ q *_) (e i j) }
          ; homo = λ X Y i j → Z.*-distribˡ-+ (+ q) (X i j) (Y i j) }
        ; ε-homo = λ i j → Z.*-zeroʳ (+ q) }
      ; ⁻¹-homo = λ X i j → sym (Z.neg-distribʳ-* (+ q) (X i j)) }
    }

  module Q n = Group.ImageQuotient (C.group n) (columns n) (multiples n)

residues : ℕ → AbelianGroup _ _
residues n = record
  { isAbelianGroup = record
    { isGroup = Group.isGroup (Q.quotient n)
    ; comm = λ X Y → Q.embed n (C.comm n X Y) }
  }

module R n = AbelianGroup (residues n)

to : ∀ {n} {X Y : Matrix n 1} → X ≈ Y → R._≈_ n X Y
to {Y = Y} (W , e) = W , λ i j → trans (e i j) (Z.+-comm (Y i j) (+ q * W i j))

from : ∀ {n} {X Y : Matrix n 1} → R._≈_ n X Y → X ≈ Y
from {Y = Y} (W , e) = W , λ i j → trans (e i j) (Z.+-comm (+ q * W i j) (Y i j))

reduce : ∀ {m n} → Matrix m n → GroupHomomorphism (R.rawGroup n) (R.rawGroup m)
reduce {m} A = record
  { ⟦_⟧ = A ·_
  ; isGroupHomomorphism = record
    { isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = λ {X} {Y} e →
            to {X = A · X} {Y = A · Y} (multiply A {X} {Y} (from {X = X} {Y} e)) }
        ; homo = λ X Y → Q.embed m (H.homo X Y) }
      ; ε-homo = Q.embed m H.ε-homo }
    ; ⁻¹-homo = λ X → Q.embed m (H.⁻¹-homo X) }
  }
  where module H = GroupHomomorphism (action A)

private
  free : ∀ x → S.Fibre (+ q) (+ 0) x q
  free = S.enumerate {d = + 0} {h = 1} {r = q} (sym (Z.*-identityʳ _))
    (λ x y → mk⇔ (λ _ → ∣ᵤ⇒∣ (D.1∣ ∣ x - y ∣)) (λ _ → divides (+ 0) refl))

  count : ∀ n → F.Fibre (O {0} {n}) O (q ^ n) → Order (R.group n) (q ^ n)
  count n (F.classes f _ cover uniq) = order f hit
    (λ i j e → uniq i j (from {X = f i} {Y = f j} e))
    where
    hit : ∀ X → ∃ λ i → R._≈_ n X (f i)
    hit X = let i , e = cover X (O , (λ ())) in i , to {X = X} {Y = f i} e

cardinality : ∀ n → Order (R.group n) (q ^ n)
cardinality n = count n (F.zero-block {A = O {0} {n}} O ≋-refl free)
