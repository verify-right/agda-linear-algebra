{-# OPTIONS --safe --without-K #-}
-- Weak (left) kernels of integer matrices from the Smith certificate U·A·V = D, any shape.
-- K: the rows of U at the zero rows of D (other rows replaced by 0); K·A = 0 since U·A = D·V⁻¹.
-- Spanning: if X·A = 0, put Y = X·U⁻¹. Then Y·D = X·A·V = 0, and since D is diagonal (`Smith.off-diagonal`) and
-- ℤ has no zero divisors, Y vanishes at every row where D has a nonzero entry. So X = Y·U = L·K with L = Y masked.
-- Gives `Freyd.Kernel.WeakKernel` over ℤ, hence kernels of Freyd maps between finitely presented abelian groups.
module Integer.WeakKernel where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (all?; toℕ-injective) renaming (_≟_ to _≟F_)
import Data.Fin.Properties
import Relation.Nullary
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Equivalent; Invertible)
open import Integer.Smith using (Smith; smith; D; equivalent; normal; off-diagonal)
open import Freyd.Kernel ZP.+-*-commutativeRing using (WeakKernel)

private
  I-diag : ∀ {n} (i : Fin n) → I i i ≡ + 1
  I-diag Fin.zero = refl
  I-diag (Fin.suc i) = I-diag i

  I-off : ∀ {n} (i l : Fin n) → i ≢ l → I i l ≡ + 0
  I-off Fin.zero Fin.zero ne = ⊥-elim (ne refl)
  I-off Fin.zero (Fin.suc l) ne = refl
  I-off (Fin.suc i) Fin.zero ne = refl
  I-off (Fin.suc i) (Fin.suc l) ne = I-off i l (λ e → ne (cong Fin.suc e))

  sum-zeros : ∀ {n} (f : Fin n → ℤ) → (∀ l → f l ≡ + 0) → sum f ≡ + 0
  sum-zeros {n} f z = trans (sum-cong-≋ {n} z) (sum-zero n)

-- A vector killed by a Smith-form matrix vanishes at every row carrying a nonzero entry.
smith-kills : ∀ {m n} {Dm : Matrix m n} → Smith Dm → (y : Fin m → ℤ) → (∀ j → sum (λ l → y l ℤ.* Dm l j) ≡ + 0) →
  ∀ i j → Dm i j ≢ + 0 → y i ≡ + 0
smith-kills {m} {Dm = Dm} s y yD i j nz with toℕ i NP.≟ toℕ j
... | no ne = ⊥-elim (nz (off-diagonal s i j ne))
... | yes e with ZP.i*j≡0⇒i≡0∨j≡0 (y i) single
  where
  f : Fin m → ℤ
  f l = y l ℤ.* Dm l j
  pick : ∀ l → f l ≡ I i l ℤ.* f l
  pick l with i ≟F l
  ... | yes refl = sym (trans (cong (ℤ._* f l) (I-diag i)) (ZP.*-identityˡ (f l)))
  ... | no ne = trans (trans (cong (y l ℤ.*_) (off-diagonal s l j (λ e′ → ne (toℕ-injective (trans e (sym e′)))))) (ZP.*-zeroʳ (y l)))
                  (sym (trans (cong (ℤ._* f l) (I-off i l ne)) (ZP.*-zeroˡ (f l))))
  single : y i ℤ.* Dm i j ≡ + 0
  single = trans (sym (delta-left i f)) (trans (sym (sum-cong-≋ {m} pick)) (yD j))
... | inj₁ yi = yi
... | inj₂ dz = ⊥-elim (nz dz)

private
  sel : ∀ {P : Set} → Dec P → ℤ → ℤ
  sel (yes _) a = a
  sel (no _) _ = + 0

  module At {m n} (A : Matrix m n) where
    R = smith A
    Dm = D R
    E = equivalent R
    Ul = Equivalent.left-factor E
    Vr = Equivalent.right-factor E
    Ui = Invertible.inverse (Equivalent.left-invertible E)
    Vi = Invertible.inverse (Equivalent.right-invertible E)

    zero-row : ∀ i → Dec (∀ j → Dm i j ≡ + 0)
    zero-row i = all? (λ j → Dm i j ZP.≟ + 0)

    K : Matrix m m
    K i l = sel (zero-row i) (Ul i l)

    -- U·A = D·V⁻¹.
    UA : Ul · A ≋ Dm · Vi
    UA = ≋-trans (≋-sym (·-identityʳ (Ul · A)))
      (≋-trans (·-cong (≋-refl {A = Ul · A}) (≋-sym (Invertible.right (Equivalent.right-invertible E))))
        (≋-trans (≋-sym (·-assoc (Ul · A) Vr Vi)) (·-cong (Equivalent.certificate E) (≋-refl {A = Vi}))))

    K-zero : K · A ≋ O
    K-zero i j with zero-row i
    ... | yes z = trans (UA i j) (sum-zeros _ (λ l → trans (cong (ℤ._* Vi l j) (z l)) (ZP.*-zeroˡ (Vi l j))))
    ... | no _ = sum-zeros _ (λ l → ZP.*-zeroˡ (A l j))

    factor : ∀ {p} (X : Matrix p m) → X · A ≋ O → ∃ λ (L : Matrix p m) → L · K ≋ X
    factor {p} X XA = L , LK
      where
      Y = X · Ui
      -- Y·D = X·U⁻¹·U·A·V = X·A·V = 0.
      YD : Y · Dm ≋ O
      YD = ≋-trans (·-cong (≋-refl {A = Y}) (≋-sym (Equivalent.certificate E)))
        (≋-trans (≋-sym (·-assoc Y (Ul · A) Vr)) (≋-trans (·-cong (≋-trans (≋-sym (·-assoc Y Ul A))
          (≋-trans (·-cong (≋-trans (·-assoc X Ui Ul) (≋-trans (·-cong (≋-refl {A = X}) (Invertible.left (Equivalent.left-invertible E))) (·-identityʳ X))) (≋-refl {A = A})) XA))
          (≋-refl {A = Vr})) (λ r j → sum-zeros _ (λ l → ZP.*-zeroˡ (Vr l j)))))
      Yz : ∀ r i → ¬ (∀ j → Dm i j ≡ + 0) → Y r i ≡ + 0
      Yz r i nz with all? (λ j → Dm i j ZP.≟ + 0) | Data.Fin.Properties.any? (λ j → Relation.Nullary.¬? (Dm i j ZP.≟ + 0))
      ... | yes z | _ = ⊥-elim (nz z)
      ... | no _ | yes (j , dj) = smith-kills (normal R) (Y r) (YD r) i j dj
      ... | no ¬z | no none = ⊥-elim (¬z (λ j → decide j))
        where
        decide : ∀ j → Dm i j ≡ + 0
        decide j with Dm i j ZP.≟ + 0
        ... | yes e = e
        ... | no ne = ⊥-elim (none (j , ne))
      L : Matrix p m
      L r i = sel (zero-row i) (Y r i)
      term : ∀ r l i → L r i ℤ.* K i l ≡ Y r i ℤ.* Ul i l
      term r l i with zero-row i
      ... | yes _ = refl
      ... | no nz = trans (ZP.*-zeroˡ (+ 0)) (sym (trans (cong (ℤ._* Ul i l) (Yz r i nz)) (ZP.*-zeroˡ (Ul i l))))
      LK : L · K ≋ X
      LK r l = trans (sum-cong-≋ {m} (term r l))
        (≋-trans (·-assoc X Ui Ul) (≋-trans (·-cong (≋-refl {A = X}) (Invertible.left (Equivalent.left-invertible E))) (·-identityʳ X)) r l)

integerWeakKernel : WeakKernel
integerWeakKernel = record
  { ker = λ {m} A → m , At.K A
  ; ker-zero = At.K-zero
  ; ker-fact = λ A X XA → At.factor A X XA
  }
