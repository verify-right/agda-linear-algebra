{-# OPTIONS --safe --without-K #-}
-- Congruence modulo a rectangular matrix whose entries vanish off the main diagonal (a Smith form D : Matrix m n).
-- Row i with i < n has pivot dᵢ = D i i; rows i ≥ n are zero, so their pivot is 0. Then v ≡ w mod D exactly when,
-- for every row i, vᵢ = wᵢ + dᵢ·x for some x (`cong-rect⇒`, `cong-rect⇐`). This extends `Matrix.QuotientDiagonal`
-- from square to rectangular matrices.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.QuotientRectangular {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (toℕ-fromℕ<; fromℕ<-toℕ; toℕ-injective)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Data.Empty using (⊥-elim)
open import Matrix.Base semiring
open import Matrix.QuotientRelation R

-- A sum with a single possibly nonzero term.
sum-point : ∀ {k} (f : Fin k → Carrier) (j : Fin k) → (∀ l → ¬ l P.≡ j → f l ≈ 0#) → sum f ≈ f j
sum-point {ℕ.suc k} f Fin.zero h = trans (+-cong refl (trans (sum-cong-≋ {k} (λ l → h (Fin.suc l) (λ ()))) (sum-zero k))) (+-identityʳ _)
sum-point {ℕ.suc k} f (Fin.suc j) h = trans (+-cong (h Fin.zero (λ ())) (sum-point (λ l → f (Fin.suc l)) j (λ l ne → h (Fin.suc l) (λ e → ne (P.cong (λ { (Fin.suc t) → t ; Fin.zero → l }) e))))) (+-identityˡ _)

module _ {m n : ℕ} (D : Matrix m n) (off : ∀ i j → ¬ toℕ i P.≡ toℕ j → D i j ≈ 0#) where

  -- (D·z)ᵢ for a row with a pivot
  apply-in : ∀ (z : Col n) i (lt : toℕ i ℕ.< n) → (D · z) i Fin.zero ≈ D i (fromℕ< lt) * z (fromℕ< lt) Fin.zero
  apply-in z i lt = sum-point (λ l → D i l * z l Fin.zero) (fromℕ< lt) λ l ne →
    trans (*-cong (off i l (λ e → ne (toℕ-injective (P.trans (P.sym e) (P.sym (toℕ-fromℕ< lt)))))) refl) (zeroˡ _)

  -- (D·z)ᵢ for a zero row
  apply-out : ∀ (z : Col n) i → ¬ toℕ i ℕ.< n → (D · z) i Fin.zero ≈ 0#
  apply-out z i nlt = trans (sum-cong-≋ {n} (λ l → trans (*-cong (off i l (λ e → nlt (P.subst (ℕ._< n) (P.sym e) (Data.Fin.Properties.toℕ<n l)))) refl) (zeroˡ _))) (sum-zero n)
    where import Data.Fin.Properties

  -- The pivot of row i: D i i if i < n, else 0.
  ddᵈ : ∀ (i : Fin m) → Dec (toℕ i ℕ.< n) → Carrier
  ddᵈ i (yes lt) = D i (fromℕ< lt)
  ddᵈ i (no _) = 0#

  dd : Fin m → Carrier
  dd i = ddᵈ i (toℕ i NP.<? n)

  ⇒ᵈ : ∀ {v w : Col m} z → v ≋ w ⊞ D · z → ∀ i (dc : Dec (toℕ i ℕ.< n)) → ∃ λ x → v i Fin.zero ≈ w i Fin.zero + ddᵈ i dc * x
  ⇒ᵈ z p i (yes lt) = z (fromℕ< lt) Fin.zero , trans (p i Fin.zero) (+-cong refl (apply-in z i lt))
  ⇒ᵈ z p i (no nlt) = 0# , trans (p i Fin.zero) (+-cong refl (trans (apply-out z i nlt) (sym (zeroˡ 0#))))

  cong-rect⇒ : ∀ {v w : Col m} → Cong D v w → ∀ i → ∃ λ x → v i Fin.zero ≈ w i Fin.zero + dd i * x
  cong-rect⇒ (z , p) i = ⇒ᵈ z p i (toℕ i NP.<? n)

  module _ {v w : Col m} (h : ∀ i → ∃ λ x → v i Fin.zero ≈ w i Fin.zero + dd i * x) where

    pickᵈ : (j : Fin n) → Dec (toℕ j ℕ.< m) → Carrier
    pickᵈ j (yes lt) = proj₁ (h (fromℕ< lt))
    pickᵈ j (no _) = 0#

    pick : Col n
    pick j _ = pickᵈ j (toℕ j NP.<? m)

    pickᵈ-at : ∀ i (lt : toℕ i ℕ.< n) (dc : Dec (toℕ (fromℕ< lt) ℕ.< m)) → pickᵈ (fromℕ< lt) dc ≈ proj₁ (h i)
    pickᵈ-at i lt (yes lt′) = P.subst (λ t → proj₁ (h t) ≈ proj₁ (h i)) (P.sym eq) refl
      where eq : fromℕ< lt′ P.≡ i
            eq = toℕ-injective (P.trans (toℕ-fromℕ< lt′) (toℕ-fromℕ< lt))
    pickᵈ-at i lt (no nlt) = ⊥-elim (nlt (P.subst (ℕ._< m) (P.sym (toℕ-fromℕ< lt)) (Data.Fin.Properties.toℕ<n i)))
      where import Data.Fin.Properties

    ⇐ᵈ : ∀ i (dc : Dec (toℕ i ℕ.< n)) → v i Fin.zero ≈ w i Fin.zero + ddᵈ i dc * proj₁ (h i) →
         v i Fin.zero ≈ w i Fin.zero + (D · pick) i Fin.zero
    ⇐ᵈ i (yes lt) e = trans e (+-cong refl (sym (trans (apply-in pick i lt)
      (*-cong refl (pickᵈ-at i lt (toℕ (fromℕ< lt) NP.<? m))))))
    ⇐ᵈ i (no nlt) e = trans e (+-cong refl (trans (zeroˡ _) (sym (apply-out pick i nlt))))

    cong-rect⇐ : Cong D v w
    cong-rect⇐ = pick , λ { i Fin.zero → ⇐ᵈ i (toℕ i NP.<? n) (proj₂ (h i)) }
