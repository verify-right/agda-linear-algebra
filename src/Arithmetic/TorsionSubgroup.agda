{-# OPTIONS --safe --without-K #-}
-- The torsion subgroup of coker A, for an integer matrix A : ℤⁿ → ℤᵐ, as an explicit group.
--
-- An element is a column x ∈ ℤᵐ with a witness (k , y) that (k+1)·x = A·y. Two elements are equal when their
-- columns differ by an element of im A. So the group is a subgroup of `Arithmetic.MatrixIndex.Quot.quotient A`,
-- and no quotient type is needed. `Group.ExactIndex.Order G h` states that G has exactly h classes.
--
--   `torsion-subgroup`  the abelian group Tor(coker A);
--   `from-listing`      a repetition-free listing of the torsion classes gives its order;
--   `smith-torsion`     its order is the product of the pivots of any Smith form of A;
--   `same-image`        the order depends only on im A, not on the relation columns chosen to generate it.
--
-- Reference: W. Stein, Algebraic Number Theory, a Computational Approach, Theorem 2.1.2 and Proposition 2.1.5,
-- https://wstein.org/books/ant/ant.pdf
module Arithmetic.TorsionSubgroup where

open import Agda.Primitive using (lzero)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup; Group)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Result)
open import Arithmetic.Saturation using (scale; linear)
open import Arithmetic.MatrixIndex using (_⊞_; add; index; columns; action; module Quot)
open import Arithmetic.SmithTorsionDiagonal using (Torsion; Listing; diagonal)
open import Arithmetic.SmithTorsion using (transport)
open import Group.ExactIndex using (Order; order)

private
  variable m n p : ℕ

  negate : Matrix m 1 → Matrix m 1
  negate x i j = - x i j

  module Laws (m : ℕ) = AbelianGroup (columns m)

------------------------------------------------------------------------
-- Torsion columns are closed under the group operations.

torsion-resp : (A : Matrix m n) {x x′ : Matrix m 1} → x ≋ x′ → Torsion A x → Torsion A x′
torsion-resp A q (k , y , e) = k , y , λ i j → trans (e i j) (cong (_* + suc k) (q i j))

image-torsion : (A : Matrix m n) (y : Matrix n 1) → Torsion A (A · y)
image-torsion A y = 0 , y , λ i j → sym (Z.*-identityʳ _)

private
  zero-torsion : (A : Matrix m n) → Torsion A O
  zero-torsion A = torsion-resp A (·-zeroʳ A) (image-torsion A O)

  common : ∀ a b k l → (a * k) * l + (b * l) * k ≡ (a + b) * (k * l)
  common = solve-∀

  -- If (k+1)·x = A·y and (l+1)·z = A·w, then (k+1)(l+1)·(x+z) = A·((l+1)·y + (k+1)·w).
  add-torsion : (A : Matrix m n) (x z : Matrix m 1) → Torsion A x → Torsion A z → Torsion A (x ⊞ z)
  add-torsion A x z (k , y , e) (l , w , f) =
    l N.+ k N.* suc l , scale (+ suc l) y ⊞ scale (+ suc k) w , λ i j →
      trans (add A (scale (+ suc l) y) (scale (+ suc k) w) i j)
        (trans (cong₂ _+_ (trans (linear A (+ suc l) y i j) (cong (_* + suc l) (e i j)))
                          (trans (linear A (+ suc k) w i j) (cong (_* + suc k) (f i j))))
          (trans (common (x i j) (z i j) (+ suc k) (+ suc l))
            (cong ((x i j + z i j) *_) (sym (Z.pos-* (suc k) (suc l))))))

  neg-torsion : (A : Matrix m n) (x : Matrix m 1) → Torsion A x → Torsion A (negate x)
  neg-torsion A x (k , y , e) = k , negate y , λ i j →
    trans (GroupHomomorphism.⁻¹-homo (action A) y i j)
      (trans (cong -_ (e i j)) (Z.neg-distribˡ-* (x i j) (+ suc k)))
    where open import Algebra.Morphism.Bundles using (GroupHomomorphism)

------------------------------------------------------------------------
-- The group

torsion-subgroup : Matrix m n → AbelianGroup lzero lzero
torsion-subgroup {m} A = record
  { Carrier = ∃ (Torsion A)
  ; _≈_ = λ x y → proj₁ x Q.∼ proj₁ y
  ; _∙_ = λ x y → proj₁ x ⊞ proj₁ y , add-torsion A (proj₁ x) (proj₁ y) (proj₂ x) (proj₂ y)
  ; ε = O , zero-torsion A
  ; _⁻¹ = λ x → negate (proj₁ x) , neg-torsion A (proj₁ x) (proj₂ x)
  ; isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record { refl = G.refl ; sym = G.sym ; trans = G.trans }
            ; ∙-cong = G.∙-cong }
          ; assoc = λ x y z → G.assoc (proj₁ x) (proj₁ y) (proj₁ z) }
        ; identity = (λ x → G.identityˡ (proj₁ x)) , (λ x → G.identityʳ (proj₁ x)) }
      ; inverse = (λ x → G.inverseˡ (proj₁ x)) , (λ x → G.inverseʳ (proj₁ x))
      ; ⁻¹-cong = G.⁻¹-cong }
    ; comm = λ x y → Q.embed (Laws.comm m (proj₁ x) (proj₁ y)) }
  }
  where
  module Q = Quot A
  module G = Group Q.quotient

-- Tor(coker A) has exactly h elements.
TorsionCount : Matrix m n → ℕ → Set
TorsionCount A h = Order (AbelianGroup.group (torsion-subgroup A)) h

------------------------------------------------------------------------
-- Its order

from-listing : (A : Matrix m n) {h : ℕ} → Listing A h → TorsionCount A h
from-listing A L = order
  (λ b → rep′ b , torsion-resp A (drop b) (torsion b O))
  (λ x → covers (proj₁ x) (proj₂ x))
  (λ b b′ e → separates b b′ (proj₁ e) (proj₂ e))
  where
  open Listing L
  drop : ∀ b → A · O ⊞ rep′ b ≋ rep′ b
  drop b i j = trans (cong (_+ rep′ b i j) (·-zeroʳ A i j)) (Z.+-identityˡ _)

smith-torsion : {A : Matrix m n} (s : Result A) → TorsionCount A (index (Result.normal s))
smith-torsion {A = A} s = from-listing A (transport (Result.equivalent s) (diagonal (Result.normal s)))

------------------------------------------------------------------------
-- Presentations with the same relation lattice have the same torsion order.

private
  through : (A : Matrix m n) (B : Matrix m p) (X : Matrix p n) → A ≋ B · X →
    ∀ (y : Matrix n 1) → A · y ≋ B · (X · y)
  through A B X e y = ≋-trans (·-cong {B = y} e ≋-refl) (·-assoc B X y)

  move : (A : Matrix m n) (B : Matrix m p) (X : Matrix p n) → A ≋ B · X → ∀ x → Torsion A x → Torsion B x
  move A B X e x (k , y , t) = k , X · y , ≋-trans (≋-sym (through A B X e y)) t

  relate : (A : Matrix m n) (B : Matrix m p) (X : Matrix p n) → A ≋ B · X →
    ∀ x z → Quot._∼_ A x z → Quot._∼_ B x z
  relate A B X e x z (y , t) = X · y , λ i j → trans (t i j) (cong (_+ z i j) (through A B X e y i j))

same-image : (A : Matrix m n) (B : Matrix m p) (X : Matrix p n) (Y : Matrix n p) →
  A ≋ B · X → B ≋ A · Y → ∀ {h} → TorsionCount A h → TorsionCount B h
same-image A B X Y e f (order rep covers unique) = order
  (λ b → col b , move A B X e (col b) (proj₂ (rep b)))
  (λ x → let b , t = covers (proj₁ x , move B A Y f (proj₁ x) (proj₂ x)) in b , relate A B X e (proj₁ x) (col b) t)
  (λ b b′ t → unique b b′ (relate B A Y f (col b) (col b′) t))
  where
  col = λ b → proj₁ (rep b)
