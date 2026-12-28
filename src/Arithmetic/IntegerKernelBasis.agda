{-# OPTIONS --safe --without-K #-}
-- BC-6 (prefix): integer right-kernel generators of an integer matrix, with soundness and spanning.
--
-- For A : m × n over ℤ, `rightKernel A` is a k × n integer matrix K whose rows v satisfy A v = 0, and every
-- integer row family X (p × n) with A xᵢ = 0 for all rows factors as X = L · K.
-- Proof: `Integer.WeakKernel.integerWeakKernel` (Smith form U A V = D) applied to Aᵀ; the two statements
-- differ from it only by transposition (X · Aᵀ = 0 ⇔ A · Xᵀ = 0, using commutativity of ℤ).
-- Not proved here: linear independence of the generators, and rational denominator clearing
-- (x ∈ ℚⁿ, A x = 0 ⇒ d x ∈ ℤⁿ for a common denominator d > 0).
module Arithmetic.IntegerKernelBasis where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (all?)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Freyd.Kernel ZP.+-*-commutativeRing using (WeakKernel)
open import Integer.WeakKernel using (integerWeakKernel)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Equivalent; Invertible)
open import Integer.Smith using (smith; D; equivalent)
import Data.Empty

open WeakKernel integerWeakKernel

-- Rows of A v = 0 written with the vector on the right.
Kills : ∀ {m n p} → Matrix m n → Matrix p n → Set
Kills A X = ∀ i j → sum (λ l → A j l ℤ.* X i l) ≡ + 0

private
  swap : ∀ {m n p} (A : Matrix m n) (X : Matrix p n) →
    (X · (A ᵀ)) ≋ (λ _ _ → + 0) → Kills A X
  swap A X h i j = trans (sum-cong-≋ (λ l → ZP.*-comm (A j l) (X i l))) (h i j)

  unswap : ∀ {m n p} (A : Matrix m n) (X : Matrix p n) →
    Kills A X → (X · (A ᵀ)) ≋ (λ _ _ → + 0)
  unswap A X h i j = trans (sum-cong-≋ (λ l → ZP.*-comm (X i l) (A j l))) (h i j)

rightKernel : ∀ {m n} → Matrix m n → Σ ℕ (λ k → Matrix k n)
rightKernel A = ker (A ᵀ)

rightKernel-sound : ∀ {m n} (A : Matrix m n) → Kills A (proj₂ (rightKernel A))
rightKernel-sound A = swap A _ (ker-zero (A ᵀ))

rightKernel-spans : ∀ {m n p} (A : Matrix m n) (X : Matrix p n) → Kills A X →
  ∃ λ (L : Matrix p (proj₁ (rightKernel A))) → (L · proj₂ (rightKernel A)) ≋ X
rightKernel-spans A X h = ker-fact (A ᵀ) X (unswap A X h)

-- Independence.  The kernel matrix is K = mask · U, where U is the left Smith factor of Aᵀ and the mask keeps the
-- rows i at which the Smith form D of Aᵀ is zero.  Rows at nonzero rows of D are 0.  Since U is invertible,
-- the generators (rows of K at zero rows of D) are linearly independent.
private
  module S {m n} (A : Matrix m n) where
    R = smith (A ᵀ)
    E = equivalent R
    Ul = Equivalent.left-factor E
    Ui = Invertible.inverse (Equivalent.left-invertible E)
    zero-row : ∀ i → Dec (∀ j → D R i j ≡ + 0)
    zero-row i = all? (λ j → D R i j ZP.≟ + 0)

  sel : ∀ {P : Set} → Dec P → ℤ → ℤ
  sel (yes _) a = a
  sel (no _) _ = + 0

  sel-yes : ∀ {P : Set} (d : Dec P) → P → ∀ a → sel d a ≡ a
  sel-yes (yes _) _ _ = refl
  sel-yes (no ¬p) p _ = Data.Empty.⊥-elim (¬p p)

-- Rows i of K at which the Smith form of Aᵀ vanishes.
ZeroD : ∀ {m n} → Matrix m n → Fin n → Set
ZeroD A i = ∀ j → D (smith (A ᵀ)) i j ≡ + 0

rightKernel-independent : ∀ {m n} (A : Matrix m n) (c : Fin n → ℤ) →
  (∀ l → sum (λ i → c i ℤ.* proj₂ (rightKernel A) i l) ≡ + 0) → ∀ i → ZeroD A i → c i ≡ + 0
rightKernel-independent {m} {n} A c h i zi = trans (sym (sel-yes (zero-row i) zi (c i))) (cu Fin.zero i)
  where
  open S A
  c′ : Fin n → ℤ
  c′ r = sel (zero-row r) (c r)
  term : ∀ l r → c′ r ℤ.* Ul r l ≡ c r ℤ.* proj₂ (rightKernel A) r l
  term l r with zero-row r
  ... | yes _ = refl
  ... | no _ = trans (ZP.*-zeroˡ (Ul r l)) (sym (ZP.*-zeroʳ (c r)))
  row′ : Matrix 1 n
  row′ _ r = c′ r
  rU : (row′ · Ul) ≋ O
  rU _ l = trans (sum-cong-≋ (term l)) (h l)
  cu : row′ ≋ O
  cu = ≋-trans (≋-sym (·-identityʳ row′))
        (≋-trans (·-cong (≋-refl {A = row′}) (≋-sym (Invertible.right (Equivalent.left-invertible E))))
          (≋-trans (≋-sym (·-assoc row′ Ul Ui)) (≋-trans (·-cong rU (≋-refl {A = Ui})) (λ r j → trans (sum-cong-≋ (λ l → ZP.*-zeroˡ (Ui l j))) (sum-zero n)))))
