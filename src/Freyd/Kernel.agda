{-# OPTIONS --safe --without-K #-}
-- Kernel of a Freyd map from two weak kernels (row-matrix form of Posur's construction, Appl. Categ. Struct. 29 (2021), §3).
-- A weak kernel of M returns K with K·M = 0 through which every V with V·M = 0 factors (V = L·K); uniqueness is not required.
-- For F : A → B (datum F, witness W):
--   1. weak kernel of [F ; −ρB] gives [X Y] with X·F = Y·ρB;
--   2. weak kernel of [X ; −ρA] gives [P Q] with P·X = Q·ρA;
--   3. the kernel object is the presentation P (generators = rows of X, relations = rows of P); its inclusion into A has
--      datum X and witness Q;
--   4. F ∘ inclusion ≈ 0 with witness Y.
-- 5. `Lift`: a map g with datum g · datum f = L · ρB factors through the inclusion; `Unique`: maps into the kernel with equal
--    composites into A are equal (both from the two weak-kernel factorisations). The weak-kernel operation is a parameter: the integer
-- instance needs the spanning property of `Integer.Kernel` (soundness only is proved there); field instances use elimination.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Bundles
import Level
module Freyd.Kernel {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; semiring; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ; -‿inverseʳ; -‿inverseˡ; +-assoc; +-comm; *-cong; zeroˡ; zeroʳ)
open import Matrix.Base semiring using (Matrix; sum; sum-zero; sum-cong-≋; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc)
open import Algebra.Properties.CommutativeMonoid.Sum (Algebra.Bundles.Semiring.+-commutativeMonoid semiring) using (∑-distrib-+)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; equal; _⊞_; ⊞-cong; ≋⇒≈P; ·-distribʳ-⊞)
open import Freyd.Cokernel semiring using (stack; sum-split; zeroMap)
open import Freyd.RingBridge R using (negM; zero-·; _≈¹_; one; ≈P⇒≈¹; ≈¹⇒≈P)
open Obj
open Map
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_])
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

-- Row concatenation [A | B] and its column blocks.
hcat : ∀ {k p q} → Matrix k p → Matrix k q → Matrix k (p ℕ.+ q)
hcat {p = p} A B i l = [ (λ x → A i x) , (λ y → B i y) ] (splitAt p l)

colL-hcat : ∀ {k p q} (A : Matrix k p) (B : Matrix k q) → colL {p = p} {q = q} (hcat A B) ≋ A
colL-hcat {p = p} {q} A B i l rewrite FP.splitAt-↑ˡ p l q = refl

colR-hcat : ∀ {k p q} (A : Matrix k p) (B : Matrix k q) → colR {p = p} {q = q} (hcat A B) ≋ B
colR-hcat {p = p} {q} A B i l rewrite FP.splitAt-↑ʳ p q l = refl

hcat-product : ∀ {k p q n} (A : Matrix k p) (B : Matrix k q) (F : Matrix p n) (G : Matrix q n) →
  (hcat A B · stack F G) ≋ ((A · F) ⊞ (B · G))
hcat-product {k} {p} {q} {n} A B F G = ≋-trans {k} {n} (split-product (hcat A B) F G)
  (⊞-cong {k} {n} (·-cong {k} {p} {n} {colL (hcat A B)} {A} {F} {F} (colL-hcat A B) (≋-refl {p} {n} {F}))
                  (·-cong {k} {q} {n} {colR {p = p} (hcat A B)} {B} {G} {G} (colR-hcat A B) (≋-refl {q} {n} {G})))

private
  -- a + t = 0 ⇒ a = −t.
  to-neg : ∀ {a t} → a + t ≈ 0# → a ≈ - t
  to-neg {a} {t} e = trans (sym (+-identityʳ a)) (trans (+-cong refl (sym (-‿inverseʳ t))) (trans (sym (+-assoc a t (- t))) (trans (+-cong e refl) (+-identityˡ _))))

  sum-zero′ : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero′ n = sum-zero n

-- L·B + L·(−B) = 0.
neg-cancel : ∀ {k q n} (L : Matrix k q) (B : Matrix q n) → ((L · B) ⊞ (L · negM B)) ≋ (λ _ _ → 0#)
neg-cancel {q = q} L B i j = trans (sym (∑-distrib-+ {q} (λ l → L i l * B l j) (λ l → L i l * (- B l j))))
  (trans (sum-cong-≋ {q} (λ l → trans (sym (CommutativeRing.distribˡ R (L i l) (B l j) (- B l j)))
    (trans (*-cong refl (-‿inverseʳ (B l j))) (zeroʳ _)))) (sum-zero′ q))

-- D·X + (−D)·X = 0.
neg-cancelˡ : ∀ {k p n} (D : Matrix k p) (X : Matrix p n) → ((D · X) ⊞ (negM D · X)) ≋ (λ _ _ → 0#)
neg-cancelˡ {p = p} D X i j = trans (sym (∑-distrib-+ {p} (λ l → D i l * X l j) (λ l → (- D i l) * X l j)))
  (trans (sum-cong-≋ {p} (λ l → trans (sym (CommutativeRing.distribʳ R (X l j) (D i l) (- D i l)))
    (trans (*-cong (-‿inverseʳ (D i l)) refl) (zeroˡ _)))) (sum-zero′ p))

-- From  K·[F ; −B] = 0  read off  X·F = Y·B  for K = [X Y].
split-equation : ∀ {k p q n} (K : Matrix k (p ℕ.+ q)) (F : Matrix p n) (B : Matrix q n) →
  (K · stack F (negM B)) ≋ (λ _ _ → 0#) → (colL K · F) ≋ (colR {p = p} K · B)
split-equation {p = p} {q = q} K F B z i j = trans (to-neg (trans (sym (split-product K F (negM B) i j)) (z i j))) (sym (to-neg (zero-sum i j)))
  where
  zero-sum : ∀ i j → (colR {p = p} K · B) i j + (colR {p = p} K · negM B) i j ≈ 0#
  zero-sum = neg-cancel (colR {p = p} K) B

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

    -- Step 5: the lift of g : T → A with  datum g · datum f = L · ρB  (g kills f).
    module Lift {T : Obj} (g : Map T A) (L : Matrix (gen T) (rel B)) (gf : (datum g · datum f) ≋ (L · ρ B)) where
      V₁ : Matrix (gen T) (gen A ℕ.+ rel B)
      V₁ = hcat (datum g) L

      V₁M : (V₁ · stack (datum f) (negM (ρ B))) ≋ (λ _ _ → 0#)
      V₁M = ≋-trans {m = gen T} {n = gen B} (hcat-product (datum g) L (datum f) (negM (ρ B)))
        (≋-trans {m = gen T} {n = gen B} (⊞-cong {gen T} {gen B} gf (≋-refl {gen T} {gen B} {L · negM (ρ B)})) (neg-cancel L (ρ B)))

      fac₁ = ker-fact (stack (datum f) (negM (ρ B))) V₁ V₁M
      Tm : Matrix (gen T) k₁
      Tm = proj₁ fac₁

      TX : (Tm · X) ≋ datum g
      TX i l = trans (proj₂ fac₁ i (l ↑ˡ rel B)) (colL-hcat (datum g) L i l)

      V₂ : Matrix (rel T) (k₁ ℕ.+ rel A)
      V₂ = hcat (ρ T · Tm) (witness g)

      ρTX : ((ρ T · Tm) · X) ≋ (witness g · ρ A)
      ρTX = ≋-trans {m = rel T} {n = gen A} (·-assoc (ρ T) Tm X)
        (≋-trans {m = rel T} {n = gen A} (·-cong {rel T} {gen T} {gen A} {ρ T} {ρ T} {Tm · X} {datum g} (≋-refl {rel T} {gen T} {ρ T}) TX) (respects g))

      V₂M : (V₂ · stack X (negM (ρ A))) ≋ (λ _ _ → 0#)
      V₂M = ≋-trans {m = rel T} {n = gen A} (hcat-product (ρ T · Tm) (witness g) X (negM (ρ A)))
        (≋-trans {m = rel T} {n = gen A} (⊞-cong {rel T} {gen A} ρTX (≋-refl {rel T} {gen A} {witness g · negM (ρ A)})) (neg-cancel (witness g) (ρ A)))

      fac₂ = ker-fact (stack X (negM (ρ A))) V₂ V₂M
      Vl : Matrix (rel T) k₂
      Vl = proj₁ fac₂

      VP : (Vl · P) ≋ (ρ T · Tm)
      VP i c = trans (proj₂ fac₂ i (c ↑ˡ rel A)) (colL-hcat (ρ T · Tm) (witness g) i c)

      lift : Map T kernel
      lift = map Tm Vl (≋-sym {rel T} {k₁} VP)

      lift-factors : (inclusion ∘ lift) ≈P g
      lift-factors = ≋⇒≈P TX

    -- Uniqueness: maps into the kernel with equal composites into A are equal.
    module Unique {T : Obj} (h₁ h₂ : Map T kernel) (e : (inclusion ∘ h₁) ≈P (inclusion ∘ h₂)) where
      D₁ = datum h₁
      D₂ = datum h₂
      Z : Matrix (gen T) (rel A)
      Z = _≈¹_.H (≈P⇒≈¹ e)
      e₁ : (D₁ · X) ≋ ((D₂ · X) ⊞ (Z · ρ A))
      e₁ = _≈¹_.eq (≈P⇒≈¹ e)

      D : Matrix (gen T) k₁
      D = D₁ ⊞ negM D₂

      DX : (D · X) ≋ (Z · ρ A)
      DX i j = trans (·-distribʳ-⊞ D₁ (negM D₂) X i j)
        (trans (+-cong (e₁ i j) refl) (trans (+-cong (+-comm _ _) refl) (trans (+-assoc _ _ _)
          (trans (+-cong refl (neg-cancelˡ D₂ X i j)) (+-identityʳ _)))))

      V : Matrix (gen T) (k₁ ℕ.+ rel A)
      V = hcat D Z

      VM : (V · stack X (negM (ρ A))) ≋ (λ _ _ → 0#)
      VM = ≋-trans {m = gen T} {n = gen A} (hcat-product D Z X (negM (ρ A)))
        (≋-trans {m = gen T} {n = gen A} (⊞-cong {gen T} {gen A} DX (≋-refl {gen T} {gen A} {Z · negM (ρ A)})) (neg-cancel Z (ρ A)))

      fac = ker-fact (stack X (negM (ρ A))) V VM
      N : Matrix (gen T) k₂
      N = proj₁ fac

      NP : (N · P) ≋ D
      NP i c = trans (proj₂ fac i (c ↑ˡ rel A)) (colL-hcat D Z i c)

      unique : h₁ ≈P h₂
      unique = ≈¹⇒≈P (one N (λ i j → sym (trans (+-cong refl (NP i j)) (trans (+-comm _ _) (trans (+-assoc _ _ _)
        (trans (+-cong refl (CommutativeRing.-‿inverseˡ R (D₂ i j))) (+-identityʳ _)))))))
