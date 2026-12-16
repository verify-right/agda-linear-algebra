{-# OPTIONS --safe --without-K #-}
-- Cokernel of a Freyd map f : A → B is the presentation [ρB ; datum f] (relations of B together with the image of f).
-- Here: the object, the projection B → coker f, `π ∘ f ≈P 0`, and the factorisation and the universal property (`cokernel-lift`, `cokernel-factors`, `cokernel-unique`).
-- Reference: Posur, "A constructive approach to Freyd categories" (2021), Section 3.
open import Algebra.Bundles using (Semiring)
module Freyd.Cokernel {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ; +-assoc; zeroˡ; *-identityˡ)
open import Matrix.Base R using (Matrix; sum; sum-cong-≋; sum-zero; _·_; _≋_; I; ≋-refl; ≋-trans; ≋-sym; delta-left; ·-identityʳ)
open import Freyd.Presentation R using (Obj; obj; Map; map)
open Obj
open Map
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
import Relation.Binary.PropositionalEquality as ≡

-- Σ over a concatenated index set splits.
sum-split : ∀ p q (f : Fin (p ℕ.+ q) → Carrier) → sum {p ℕ.+ q} f ≈ sum {p} (λ i → f (i ↑ˡ q)) + sum {q} (λ j → f (p ↑ʳ j))
sum-split zero q f = sym (+-identityˡ _)
sum-split (suc p) q f = trans (+-cong refl (sum-split p q (λ k → f (suc k)))) (sym (+-assoc _ _ _))

-- Vertical stacking.
stack : ∀ {p q g} → Matrix p g → Matrix q g → Matrix (p ℕ.+ q) g
stack {p} A B i j = [ (λ k → A k j) , (λ k → B k j) ] (splitAt p i)

-- Left block inclusion [I | 0].
incl : ∀ p q → Matrix p (p ℕ.+ q)
incl p q i l = [ (λ k → I i k) , (λ _ → 0#) ] (splitAt p l)

coker : ∀ {A B : Obj} → Map A B → Obj
coker {A} {B} f = obj (gen B) (rel B ℕ.+ gen A) (stack (ρ B) (datum f))

π : ∀ {A B} (f : Map A B) → Map B (coker f)
π {A} {B} f = map I (incl (rel B) (gen A)) (≋-trans (·-identityʳ (ρ B)) (≋-sym split))
  where
  p = rel B
  q = gen A
  split : (incl p q · stack (ρ B) (datum f)) ≋ ρ B
  split i j = trans (sum-split p q _)
    (trans (+-cong (sum-cong-≋ {p} (λ k → by-left k)) (sum-cong-≋ {q} (λ k → by-right k)))
      (trans (+-cong (delta-left i (λ k → ρ B k j)) (sum-zero q)) (+-identityʳ _)))
    where
    by-left : ∀ k → incl p q i (k ↑ˡ q) * stack (ρ B) (datum f) (k ↑ˡ q) j ≈ I i k * ρ B k j
    by-left k rewrite FP.splitAt-↑ˡ p k q = refl
    by-right : ∀ k → incl p q i (p ↑ʳ k) * stack (ρ B) (datum f) (p ↑ʳ k) j ≈ 0#
    by-right k rewrite FP.splitAt-↑ʳ p q k = zeroˡ _

-- Right block inclusion [0 | I].
inclʳ : ∀ p q → Matrix q (p ℕ.+ q)
inclʳ p q i l = [ (λ _ → 0#) , (λ k → I i k) ] (splitAt p l)

open import Freyd.Presentation R using (_∘_; _≈P_; equal; _⊞_; ≋⇒≈P; ⊞-cong)
open Semiring R using (zeroʳ)

-- The zero map A → C.
zeroMap : ∀ A C → Map A C
zeroMap A C = map (λ _ _ → 0#) (λ _ _ → 0#) (λ i j → trans (sum-cong-≋ {gen A} (λ l → zeroʳ _)) (trans (sum-zero (gen A)) (sym (trans (sum-cong-≋ {rel C} (λ l → zeroˡ _)) (sum-zero (rel C))))))

-- Cokernel equation:  π ∘ f ≈ 0  (the generators of A map into the relations of coker f).
π∘f≈0 : ∀ {A B} (f : Map A B) → (π f ∘ f) ≈P zeroMap A (coker f)
π∘f≈0 {A} {B} f = equal Z h eq
  where
  p = rel B
  q = gen A
  S = stack (ρ B) (datum f)
  Z : Matrix (gen A) (p ℕ.+ q)
  Z _ _ = 0#
  h = inclʳ p q
  z-row : ∀ i j → (Z · S) i j ≈ 0#
  z-row i j = trans (sum-cong-≋ {p ℕ.+ q} (λ l → zeroˡ _)) (sum-zero (p ℕ.+ q))
  h-row : ∀ i j → (h · S) i j ≈ datum f i j
  h-row i j = trans (sum-split p q _)
    (trans (+-cong (sum-cong-≋ {p} (λ k → by-left k)) (sum-cong-≋ {q} (λ k → by-right k)))
      (trans (+-cong (sum-zero p) (delta-left i (λ k → datum f k j))) (+-identityˡ _)))
    where
    by-left : ∀ k → inclʳ p q i (k ↑ˡ q) * S (k ↑ˡ q) j ≈ 0#
    by-left k rewrite FP.splitAt-↑ˡ p k q = zeroˡ _
    by-right : ∀ k → inclʳ p q i (p ↑ʳ k) * S (p ↑ʳ k) j ≈ I i k * datum f k j
    by-right k rewrite FP.splitAt-↑ʳ p q k = refl
  eq : ((datum f · I) ⊞ (Z · S)) ≋ ((λ _ _ → 0#) ⊞ (h · S))
  eq i j = trans (+-cong (·-identityʳ (datum f) i j) (z-row i j)) (trans (+-identityʳ _) (sym (trans (+-cong refl (h-row i j)) (+-identityˡ _))))

------------------------------------------------------------------------
-- Universal property.  If datum f · datum g = k · ρC for some k (g kills the image of f), then g factors through π:
-- cokernel-lift g k : coker f → C  with  cokernel-lift ∘ π ≈ g.

open import Matrix.Base R using (·-identityˡ)
open import Data.Product.Base using (∃; _,_)

stack-· : ∀ {p q g r} (A : Matrix p g) (B : Matrix q g) (C : Matrix g r) → (stack A B · C) ≋ stack (A · C) (B · C)
stack-· {p} {q} {g} A B C i j = lemma (splitAt p i)
  where
  lemma : ∀ s → sum {g} (λ l → [ (λ k → A k l) , (λ k → B k l) ] s * C l j) ≈ [ (λ k → (A · C) k j) , (λ k → (B · C) k j) ] s
  lemma (inj₁ k) = refl
  lemma (inj₂ k) = refl

stack-cong : ∀ {p q g} {A A′ : Matrix p g} {B B′ : Matrix q g} → A ≋ A′ → B ≋ B′ → stack A B ≋ stack A′ B′
stack-cong {p} {q} {g} {A} {A′} {B} {B′} e e′ i j = lemma (splitAt p i)
  where
  lemma : ∀ s → [ (λ k → A k j) , (λ k → B k j) ] s ≈ [ (λ k → A′ k j) , (λ k → B′ k j) ] s
  lemma (inj₁ k) = e k j
  lemma (inj₂ k) = e′ k j

cokernel-lift : ∀ {A B C} (f : Map A B) (g : Map B C) → (∃ λ k → (datum f · datum g) ≋ (k · ρ C)) → Map (coker f) C
cokernel-lift {A} {B} {C} f g (k , kk) = map (datum g) (stack (witness g) k)
  (≋-trans (stack-· (ρ B) (datum f) (datum g)) (≋-trans (stack-cong (respects g) kk) (≋-sym (stack-· (witness g) k (ρ C)))))

cokernel-factors : ∀ {A B C} (f : Map A B) (g : Map B C) (ex : ∃ λ k → (datum f · datum g) ≋ (k · ρ C)) → (cokernel-lift f g ex ∘ π f) ≈P g
cokernel-factors f g ex = ≋⇒≈P (·-identityˡ (datum g))

-- Uniqueness: any h : coker f → C with h ∘ π ≈ g equals the lift (the lift has datum = datum g, and datum (h ∘ π) = I · datum h).
cokernel-unique : ∀ {A B C} (f : Map A B) (g : Map B C) (ex : ∃ λ k → (datum f · datum g) ≋ (k · ρ C)) (h : Map (coker f) C) →
  (h ∘ π f) ≈P g → h ≈P cokernel-lift f g ex
cokernel-unique f g ex h (equal a b e) = equal a b (≋-trans (⊞-cong (≋-sym (·-identityˡ (datum h))) ≋-refl) e)
