{-# OPTIONS --safe --without-K #-}
-- Enumerate the quotient of an integral column lattice by a full image.
module Arithmetic.MatrixIndex where

open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _,_; uncurry)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
import Algebra.Construct.Pointwise as Pointwise
private
  R = CommutativeRing.semiring Z.+-*-commutativeRing
open import Matrix.Base R
open import Matrix.Ring (CommutativeRing.ring Z.+-*-commutativeRing) using (sum-neg)
open import Matrix.Equivalence Z.+-*-commutativeRing
  using (Equivalent; Invertible; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Matrix.Corner Z.+-*-commutativeRing using (corner)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import Arithmetic.MatrixImage (+ 0) using (module Column; module Block)
open Column using (cons; tail)
open import Arithmetic.Saturation using (Full; linear; scale)
open import Arithmetic.ScalarImage using (rep; module Residue)
open import Group.ExactIndex using (Order; order)
import Group.ImageQuotient

columns : ℕ → AbelianGroup _ _
columns n = Pointwise.abelianGroup (Fin n) (Pointwise.abelianGroup (Fin 1) Z.+-0-abelianGroup)

module C n = AbelianGroup (columns n)

open import Matrix.Addition R public using (_⊞_) renaming (·-distribˡ-⊞ to add)

action : ∀ {m n} → Matrix m n → GroupHomomorphism (C.rawGroup n) (C.rawGroup m)
action {m} {n} A = record
  { ⟦_⟧ = A ·_
  ; isGroupHomomorphism = record
    { isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = ·-cong {A = A} ≋-refl }
        ; homo = add A }
      ; ε-homo = ·-zeroʳ A }
    ; ⁻¹-homo = λ X i j → trans (sum-cong-≋ (λ l → sym (Z.neg-distribʳ-* (A i l) (X l j))))
        (sum-neg (λ l → A i l * X l j)) }
  }

module Quot {m n} (A : Matrix m n) = Group.ImageQuotient (C.group n) (columns m) (action A)

Index : ∀ {m n} → Matrix m n → ℕ → Set
Index A = Order (Quot.quotient A)

private
  pivot-index : ∀ {m n h} {A : Matrix (suc m) (suc n)} d (D : Matrix m n) →
    A ≋ corner (+ suc d) D → Index D h → Index A (suc d N.* h)
  pivot-index {h = h} {A} d D e (order f cover uniq) = order g hit separate
    where
    module S = Residue (suc d)
    module L = Block (+ suc d) D e
    open Quot A using (_∼_)
    pair : Fin (suc d) → Fin h → Matrix _ 1
    pair i j = cons (rep i) (f j)

    g : Fin (suc d N.* h) → Matrix _ 1
    g k = uncurry pair (remQuot {suc d} h k)

    hit : ∀ Y → ∃ λ i → Y ∼ g i
    hit Y = let i , z , u = S.cover (Y zero zero)
                j , W , v = cover (tail Y)
            in combine i j , cons z W , λ a b → trans (step i j z W u v a b)
              (cong₂ _+_ (sym (L.split (cons z W) a b))
                (cong (λ w → uncurry pair w a b) (sym (remQuot-combine i j))))
      where
      step : ∀ i j z W → Y zero zero ≡ + suc d * z + rep i →
        tail Y ≋ D · W ⊞ f j → Y ≋ L.out (cons z W) ⊞ pair i j
      step i j z W u v zero zero = u
      step i j z W u v (suc a) b = v a b

    inject : ∀ i j a b → pair i j ∼ pair a b → combine i j ≡ combine a b
    inject i j a b (W , w) = cong₂ combine
      (S.unique i a (W zero zero) (eq zero zero))
      (uniq j b (tail W , λ l → eq (suc l)))
      where
      eq : pair i j ≋ L.out W ⊞ pair a b
      eq l k = trans (w l k) (cong (_+ pair a b l k) (L.split W l k))

    separate : ∀ i j → g i ∼ g j → i ≡ j
    separate i j p = trans (sym (combine-remQuot {suc d} h i))
      (trans (uncurry (λ a b → uncurry (inject a b) (remQuot {suc d} h j))
        (remQuot {suc d} h i) p) (combine-remQuot {suc d} h j))

  zero-index : ∀ {m n} {A : Matrix m n} → A ≋ O → Full A → Index A 1
  zero-index {N.zero} e full = order (λ _ → O) (λ _ → zero , O , (λ ())) (λ { zero zero _ → refl })
  zero-index {suc m} {n} {A} e full = ⊥-elim (impossible (full (λ _ _ → + 1)))
    where
    open import Data.Empty using (⊥; ⊥-elim)
    open import Arithmetic.Saturation using (Saturated)
    bad : ∀ d → + 0 ≡ + suc d → ⊥
    bad d ()
    impossible : Saturated A (λ _ _ → + 1) → ⊥
    impossible (d , X , w) = bad d (trans (sym vanish) (trans (w zero zero) (Z.*-identityˡ _)))
      where
      vanish : (A · X) zero zero ≡ + 0
      vanish = trans (·-cong {B = X} e ≋-refl zero zero)
        (trans (sum-cong-≋ {n} (λ l → Z.*-zeroˡ (X l zero))) (sum-zero n))

index : ∀ {m n} {D : Matrix m n} → Smith D → ℕ
index (no-rows _) = 1
index (no-cols _) = 1
index (zeros _ _) = 1
index (pivot d D e dv s) = suc d N.* index s

diagonal-index : ∀ {m n} {D : Matrix m n} (s : Smith D) → Full D → Index D (index s)
diagonal-index (no-rows D) = zero-index {A = D} (λ ())
diagonal-index (no-cols D) = zero-index {A = D} (λ i ())
diagonal-index (zeros D e) = zero-index e
diagonal-index (pivot d D e dv s) full = pivot-index d D e (diagonal-index s smaller)
  where
  module L = Block (+ suc d) D e
  smaller : Full D
  smaller Y = let c , X , w = full (cons (+ 0) Y) in c , tail X ,
    λ i j → trans (sym (L.split X (suc i) j)) (w (suc i) j)

module Change {m n} {A D : Matrix m n} (s : Equivalent A D) where
  private
    open import Arithmetic.ModularFibre (+ 0) using (module Transport)
    open Transport s using (square; from-to)
    U = left-factor s
    V = right-factor s
    u = left-invertible s
    E = inverse u
    W = inverse (right-invertible s)

    undo : ∀ (X : Matrix m 1) → E · (U · X) ≋ X
    undo X = ≋-trans (≋-sym (·-assoc E U X))
      (≋-trans (·-cong {B = X} (left u) ≋-refl) (·-identityˡ X))

    redo : ∀ (X : Matrix m 1) → U · (E · X) ≋ X
    redo X = ≋-trans (≋-sym (·-assoc U E X))
      (≋-trans (·-cong {B = X} (right u) ≋-refl) (·-identityˡ X))

    forward : ∀ (X : Matrix n 1) → D · (W · X) ≋ U · (A · X)
    forward X = ≋-trans (square (W · X))
      (·-cong {A = U} ≋-refl (·-cong {A = A} ≋-refl (from-to X)))

    backward : ∀ (X : Matrix n 1) → E · (D · X) ≋ A · (V · X)
    backward X = ≋-trans (·-cong {A = E} ≋-refl (square X)) (undo (A · (V · X)))

  full : Full A → Full D
  full f Y = let d , X , e = f (E · Y) in d , W · X ,
    ≋-trans (forward X) (≋-trans (·-cong {A = U} ≋-refl e)
      (≋-trans (linear U (+ suc d) (E · Y)) (λ i j → cong (_* + suc d) (redo Y i j))))

  transport : ∀ {h} → Index D h → Index A h
  transport (order f cover uniq) = order (λ i → E · f i) hit separate
    where
    hit : ∀ Y → ∃ λ i → Quot._∼_ A Y (E · f i)
    hit Y = let i , X , e = cover (U · Y) in i , V · X ,
      ≋-trans (≋-sym (undo Y)) (≋-trans (·-cong {A = E} ≋-refl e)
        (≋-trans (add E (D · X) (f i)) (λ l j → cong (_+ (E · f i) l j) (backward X l j))))

    separate : ∀ i j → Quot._∼_ A (E · f i) (E · f j) → i ≡ j
    separate i j (X , e) = uniq i j (W · X ,
      ≋-trans (≋-sym (redo (f i))) (≋-trans (·-cong {A = U} ≋-refl e)
        (≋-trans (add U (A · X) (E · f j))
          (λ a b → cong₂ _+_ (sym (forward X a b)) (redo (f j) a b)))))

from-result : ∀ {m n} {A : Matrix m n} (s : Result A) → Full A → Index A (index (Result.normal s))
from-result s f = transport (diagonal-index (Result.normal s) (full f))
  where open Change (Result.equivalent s)

matrix-index : ∀ {m n} (A : Matrix m n) → Full A → Index A (index (Result.normal (smith A)))
matrix-index A = from-result (smith A)

-- Keep only the pivot rows before enumerating, so a zero block
-- contributes one class even when the ambient quotient is infinite.
import Arithmetic.Saturation as Sat

diagonal-saturation : ∀ {m n} {D : Matrix m n} (s : Smith D) →
  Index (Sat.Split.F (Sat.diagonal s)) (index s)
diagonal-saturation (no-rows _) = order (λ _ → O) (λ _ → zero , O , (λ ())) (λ { zero zero _ → refl })
diagonal-saturation (no-cols _) = order (λ _ → O) (λ _ → zero , O , (λ ())) (λ { zero zero _ → refl })
diagonal-saturation (zeros _ _) = order (λ _ → O) (λ _ → zero , O , (λ ())) (λ { zero zero _ → refl })
diagonal-saturation (pivot d D e dv s) = pivot-index d (Sat.Split.F (Sat.diagonal s)) ≋-refl (diagonal-saturation s)

smith-order : ∀ {m n} {A : Matrix m n} (r : Result A) →
  Index (Sat.Split.F (Sat.from-result r)) (index (Result.normal r))
smith-order r = Change.transport eq (diagonal-saturation s)
  where
  open import Matrix.Equivalence Z.+-*-commutativeRing using (invertible-I)
  s = Result.normal r
  F = Sat.Split.F (Sat.diagonal s)
  V = right-factor (Result.equivalent r)
  v = right-invertible (Result.equivalent r)
  W = inverse v
  eq : Equivalent (F · W) F
  eq = record
    { left-factor = I
    ; right-factor = V
    ; left-invertible = invertible-I
    ; right-invertible = v
    ; certificate = ≋-trans (·-cong {B = V} (·-identityˡ (F · W)) ≋-refl)
        (≋-trans (·-assoc F W V)
          (≋-trans (·-cong {A = F} ≋-refl (left v)) (·-identityʳ F)))
    }
