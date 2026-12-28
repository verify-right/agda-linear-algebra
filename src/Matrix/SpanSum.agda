{-# OPTIONS --safe --without-K #-}
-- Column spans of products and of block rows.
--
-- Over a commutative ring let span A be the set of vectors A·X.
--   * If A = B·T then span A ⊆ span B; if T is invertible, the two spans are equal  (`span-product`, `span-basis`).
--   * span [A | B] = span A + span B                                      (`span-hcat`, `span-hcat⁻¹`).
--   * If span [W | U] = span A and span [W | V] = span B, then span [W | U | V] = span [A | B]
--                                                                       (`span-join⁻¹`, `span-join`).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SpanSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (∃; _,_; _×_)
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (hcat; vcat; hcat-vcat)
open import Matrix.Equivalence R using (Invertible; inverse; right)
open import Matrix.Addition semiring using (_⊞_; ·-distribˡ-⊞)
open import Matrix.SumIndependence R using (InSpan; hcat-split)

-- span A ⊆ span B.
_⊑_ : ∀ {m p q} → Matrix m p → Matrix m q → Set (c ⊔ ℓ)
A ⊑ B = ∀ y → InSpan A y → InSpan B y

span-cong : ∀ {m p} (A : Matrix m p) {y z : Matrix m 1} → y ≋ z → InSpan A y → InSpan A z
span-cong A e (X , h) = X , ≋-trans h e

span-+ : ∀ {m p} (A : Matrix m p) {y z : Matrix m 1} → InSpan A y → InSpan A z → InSpan A (y ⊞ z)
span-+ A (X , h) (Y , k) = X ⊞ Y , ≋-trans (·-distribˡ-⊞ A X Y) (λ i j → +-cong (h i j) (k i j))

-- Each column of A lies in span A.
span-column : ∀ {m p} (A : Matrix m p) j → InSpan A (λ i _ → A i j)
span-column A j = (λ k _ → I k j) , λ i _ → ·-identityʳ A i j

span-product : ∀ {m p q} {A : Matrix m p} (B : Matrix m q) (T : Matrix q p) → A ≋ B · T → A ⊑ B
span-product B T e y (X , h) = T · X ,
  ≋-trans (≋-sym (·-assoc B T X)) (≋-trans (·-cong {B = X} (≋-sym e) ≋-refl) h)

-- The converse inclusion for an invertible change of basis.
span-basis : ∀ {m p} (A B : Matrix m p) {T : Matrix p p} (t : Invertible T) → A ≋ B · T → B ⊑ A
span-basis A B {T} t e = span-product A (inverse t) (≋-sym (≋-trans (·-cong {B = inverse t} e ≋-refl)
  (≋-trans (·-assoc B T (inverse t)) (≋-trans (·-cong {A = B} ≋-refl (right t)) (·-identityʳ B)))))

span-hcat : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) {y z} → InSpan A y → InSpan B z → InSpan (hcat A B) (y ⊞ z)
span-hcat A B (X , h) (Y , k) = vcat X Y , λ i j → trans (hcat-vcat A B X Y i j) (+-cong (h i j) (k i j))

span-hcat⁻¹ : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) y → InSpan (hcat A B) y →
  ∃ λ a → ∃ λ b → InSpan A a × InSpan B b × (a ⊞ b) ≋ y
span-hcat⁻¹ {p = p} {q} A B y (X , h) =
  A · top , B · bottom , (top , ≋-refl) , (bottom , ≋-refl) ,
  λ i j → trans (sym (hcat-split A B X i j)) (h i j)
  where
  top : Matrix p 1
  top k = X (k ↑ˡ q)
  bottom : Matrix q 1
  bottom k = X (p ↑ʳ k)

-- The zero vector, and the inclusions of the blocks of [A | B].
span-zero : ∀ {m p} (A : Matrix m p) → InSpan A O
span-zero A = O , ·-zeroʳ A

span-left : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) → A ⊑ hcat A B
span-left A B y s = span-cong (hcat A B) (λ i j → +-identityʳ (y i j)) (span-hcat A B s (span-zero B))

span-right : ∀ {m p q} (A : Matrix m p) (B : Matrix m q) → B ⊑ hcat A B
span-right A B y s = span-cong (hcat A B) (λ i j → +-identityˡ (y i j)) (span-hcat A B (span-zero A) s)

module _ {n p q m a b} (W : Matrix n p) (U : Matrix n q) (V : Matrix n m) (A : Matrix n a) (B : Matrix n b) where

  span-join : hcat W U ⊑ A → hcat W V ⊑ B → hcat (hcat W U) V ⊑ hcat A B
  span-join f g y s = join (span-hcat⁻¹ (hcat W U) V y s)
    where
    join : (∃ λ x → ∃ λ v → InSpan (hcat W U) x × InSpan V v × (x ⊞ v) ≋ y) → InSpan (hcat A B) y
    join (x , v , sx , sv , e) = span-cong (hcat A B) e (span-hcat A B (f x sx) (g v (span-right W V v sv)))

  span-join⁻¹ : A ⊑ hcat W U → B ⊑ hcat W V → hcat A B ⊑ hcat (hcat W U) V
  span-join⁻¹ f g y s = join (span-hcat⁻¹ A B y s)
    where
    WU = hcat W U
    -- x + z = (x + w) + v when z = w + v.
    regroup : ∀ x z → InSpan WU x → (∃ λ w → ∃ λ v → InSpan W w × InSpan V v × (w ⊞ v) ≋ z) →
      InSpan (hcat WU V) (x ⊞ z)
    regroup x z sx (w , v , sw , sv , e) = span-cong (hcat WU V)
      (λ i j → trans (+-assoc (x i j) (w i j) (v i j)) (+-congˡ (e i j)))
      (span-hcat WU V (span-+ WU sx (span-left W U w sw)) sv)
    join : (∃ λ x → ∃ λ z → InSpan A x × InSpan B z × (x ⊞ z) ≋ y) → InSpan (hcat WU V) y
    join (x , z , sx , sz , e) = span-cong (hcat WU V) e
      (regroup x z (f x sx) (span-hcat⁻¹ W V z (g z sz)))
