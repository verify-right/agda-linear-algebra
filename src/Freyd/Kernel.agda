{-# OPTIONS --safe --without-K #-}
-- Kernel of a Freyd map from two weak kernels (row-matrix form of Posur's construction, Appl. Categ. Struct. 29 (2021), §3).
-- A weak kernel of M returns K with K·M = 0 through which every V with V·M = 0 factors (V = L·K); uniqueness is not required.
-- For F : A → B (datum F, witness W):
--   1. weak kernel of [F ; −ρB] gives [X Y] with X·F = Y·ρB;
--   2. weak kernel of [X ; −ρA] gives [P Q] with P·X = Q·ρA;
--   3. the kernel object is the presentation P (generators = rows of X, relations = rows of P); its inclusion into A has
--      datum X and witness Q;
--   4. F ∘ inclusion ≈ 0 with witness Y.
-- Universal property (lift, uniqueness) is not yet formalized. The weak-kernel operation is a parameter: the integer
-- instance needs the spanning property of `Integer.Kernel` (soundness only is proved there); field instances use elimination.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Bundles
import Level
module Freyd.Kernel {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; semiring; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ; -‿inverseʳ; -‿inverseˡ; +-assoc; +-comm; *-cong; zeroˡ; zeroʳ)
open import Matrix.Base semiring using (Matrix; sum; sum-zero; sum-cong-≋; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans)
open import Algebra.Properties.CommutativeMonoid.Sum (Algebra.Bundles.Semiring.+-commutativeMonoid semiring) using (∑-distrib-+)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; equal; _⊞_; ≋⇒≈P)
open import Freyd.Cokernel semiring using (stack; sum-split; zeroMap)
open import Freyd.RingBridge R using (negM; zero-·)
open Obj
open Map
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡

-- A weak kernel operation (parameter of the construction).
record WeakKernel : Set (c Level.⊔ ℓ) where
  field
    ker : ∀ {m n} → Matrix m n → Σ ℕ (λ k → Matrix k m)
    ker-zero : ∀ {m n} (M : Matrix m n) → (proj₂ (ker M) · M) ≋ (λ _ _ → 0#)
    ker-fact : ∀ {m n p} (M : Matrix m n) (V : Matrix p m) → (V · M) ≋ (λ _ _ → 0#) →
      ∃ λ (L : Matrix p (proj₁ (ker M))) → (L · proj₂ (ker M)) ≋ V

-- Column split of a matrix on a stacked index set, and the product formula.
colL : ∀ {k p q} → Matrix k (p ℕ.+ q) → Matrix k p
colL K i l = K i (l ↑ˡ _)

colR : ∀ {k p q} → Matrix k (p ℕ.+ q) → Matrix k q
colR {p = p} K i l = K i (p ↑ʳ l)

split-product : ∀ {k p q n} (K : Matrix k (p ℕ.+ q)) (F : Matrix p n) (G : Matrix q n) →
  (K · stack F G) ≋ ((colL K · F) ⊞ (colR {p = p} K · G))
split-product {k} {p} {q} {n} K F G i j = trans (sum-split p q _) (+-cong (sum-cong-≋ {p} (λ l → left l)) (sum-cong-≋ {q} (λ l → right l)))
  where
  left : ∀ l → K i (l ↑ˡ q) * stack F G (l ↑ˡ q) j ≈ K i (l ↑ˡ q) * F l j
  left l rewrite FP.splitAt-↑ˡ p l q = refl
  right : ∀ l → K i (p ↑ʳ l) * stack F G (p ↑ʳ l) j ≈ K i (p ↑ʳ l) * G l j
  right l rewrite FP.splitAt-↑ʳ p q l = refl

private
  -- a + t = 0 ⇒ a = −t.
  to-neg : ∀ {a t} → a + t ≈ 0# → a ≈ - t
  to-neg {a} {t} e = trans (sym (+-identityʳ a)) (trans (+-cong refl (sym (-‿inverseʳ t))) (trans (sym (+-assoc a t (- t))) (trans (+-cong e refl) (+-identityˡ _))))

  sum-zero′ : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero′ n = sum-zero n

-- From  K·[F ; −B] = 0  read off  X·F = Y·B  for K = [X Y].
split-equation : ∀ {k p q n} (K : Matrix k (p ℕ.+ q)) (F : Matrix p n) (B : Matrix q n) →
  (K · stack F (negM B)) ≋ (λ _ _ → 0#) → (colL K · F) ≋ (colR {p = p} K · B)
split-equation {p = p} {q = q} K F B z i j = trans (to-neg (trans (sym (split-product K F (negM B) i j)) (z i j))) (sym (to-neg (zero-sum i j)))
  where
  zero-sum : ∀ i j → (colR {p = p} K · B) i j + (colR {p = p} K · negM B) i j ≈ 0#
  zero-sum i j = trans (sym (∑-distrib-+ {q} (λ l → colR {p = p} K i l * B l j) (λ l → colR {p = p} K i l * (- B l j))))
    (trans (sum-cong-≋ {q} (λ l → trans (sym (CommutativeRing.distribˡ R (colR {p = p} K i l) (B l j) (- B l j)))
      (trans (*-cong refl (-‿inverseʳ (B l j))) (zeroʳ _)))) (sum-zero′ q))

module _ (WK : WeakKernel) where
  open WeakKernel WK

  module _ {A B : Obj} (f : Map A B) where
    -- Step 1:  [X Y] = weak kernel of [F ; −ρB].
    k₁ = proj₁ (ker (stack (datum f) (negM (ρ B))))
    K₁ = proj₂ (ker (stack (datum f) (negM (ρ B))))
    X : Matrix k₁ (gen A)
    X = colL K₁
    Y : Matrix k₁ (rel B)
    Y = colR {p = gen A} K₁
    XF≋YB : (X · datum f) ≋ (Y · ρ B)
    XF≋YB = split-equation K₁ (datum f) (ρ B) (ker-zero (stack (datum f) (negM (ρ B))))

    -- Step 2:  [P Q] = weak kernel of [X ; −ρA].
    k₂ = proj₁ (ker (stack X (negM (ρ A))))
    K₂ = proj₂ (ker (stack X (negM (ρ A))))
    P : Matrix k₂ k₁
    P = colL K₂
    Q : Matrix k₂ (rel A)
    Q = colR {p = k₁} K₂
    PX≋QA : (P · X) ≋ (Q · ρ A)
    PX≋QA = split-equation K₂ X (ρ A) (ker-zero (stack X (negM (ρ A))))

    -- Step 3: the kernel presentation and its inclusion.
    kernel : Obj
    kernel = obj k₁ k₂ P

    inclusion : Map kernel A
    inclusion = map X Q PX≋QA

    -- Step 4:  f ∘ inclusion ≈ 0  (witness Y).
    kernel-zero : (f ∘ inclusion) ≈P zeroMap kernel B
    kernel-zero = equal (λ _ _ → 0#) Y (λ i j → trans (+-cong refl (zero-· (ρ B) i j))
      (trans (+-identityʳ _) (trans (XF≋YB i j) (sym (+-identityˡ _)))))
