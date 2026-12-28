{-# OPTIONS --safe --without-K #-}
-- Defect calculus with exact kernel correction: pasting, equality and the associativity cocycle.
--
-- Data: objects, morphisms f : X ⇒ Y with composition, a scalar defect δ f and a correction corr g f ≥ 0 for each
-- composable pair satisfying the exact identity
--     δ (g ∘ f) + corr g f = δ g + δ f.                                         (exact)
-- Instances: `Arithmetic.ShtukaExact.Exact.exact` (δ_p of integral maps on lattices, corr the kernel-correction index).
-- Consequences:
--   `subadditive`   δ (g ∘ f) ≤ δ g + δ f;
--   `additive-iff`  δ (g ∘ f) = δ g + δ f  iff  corr g f = 0;
--   `cocycle`       if (h ∘ g) ∘ f = h ∘ (g ∘ f), then
--                   corr h (g ∘ f) + corr g f = corr (h ∘ g) f + corr h g          (associativity of composed certificates);
--   `iterated`      δ (h ∘ g ∘ f) ≤ δ h + δ g + δ f, with the exact form δ (h ∘ (g ∘ f)) + corr h (g ∘ f) + corr g f = δ h + δ g + δ f.
-- Scalar length defects only: invariant-factor profiles and metric distances need a separate calculus.
module Arithmetic.DefectCalculus where

open import Level using (Level; suc; _⊔_)
open import Data.Nat.Base using (ℕ; _+_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

record DefectCalculus {o h : Level} (Obj : Set o) (_⇒_ : Obj → Obj → Set h) : Set (o ⊔ h) where
  infixr 9 _∘_
  field
    _∘_ : ∀ {X Y Z} → Y ⇒ Z → X ⇒ Y → X ⇒ Z
    δ : ∀ {X Y} → X ⇒ Y → ℕ
    corr : ∀ {X Y Z} → Y ⇒ Z → X ⇒ Y → ℕ
    exact : ∀ {X Y Z} (g : Y ⇒ Z) (f : X ⇒ Y) → δ (g ∘ f) + corr g f ≡ δ g + δ f

  subadditive : ∀ {X Y Z} (g : Y ⇒ Z) (f : X ⇒ Y) → δ (g ∘ f) ≤ δ g + δ f
  subadditive g f = PE.subst (δ (g ∘ f) ≤_) (exact g f) (N.m≤m+n _ _)

  additive-iff : ∀ {X Y Z} (g : Y ⇒ Z) (f : X ⇒ Y) → (δ (g ∘ f) ≡ δ g + δ f → corr g f ≡ 0) × (corr g f ≡ 0 → δ (g ∘ f) ≡ δ g + δ f)
  additive-iff g f = fwd , bwd
    where
    fwd : δ (g ∘ f) ≡ δ g + δ f → corr g f ≡ 0
    fwd e = N.+-cancelˡ-≡ (δ (g ∘ f)) (corr g f) 0
      (PE.trans (exact g f) (PE.trans (PE.sym e) (PE.sym (N.+-identityʳ _))))
    bwd : corr g f ≡ 0 → δ (g ∘ f) ≡ δ g + δ f
    bwd z = PE.trans (PE.sym (N.+-identityʳ _)) (PE.trans (PE.cong (δ (g ∘ f) +_) (PE.sym z)) (exact g f))

  -- exact form for a triple composite
  iterated-exact : ∀ {W X Y Z} (k : Y ⇒ Z) (g : X ⇒ Y) (f : W ⇒ X) →
    δ (k ∘ (g ∘ f)) + (corr k (g ∘ f) + corr g f) ≡ δ k + (δ g + δ f)
  iterated-exact k g f = N.+-cancelˡ-≡ (δ (g ∘ f)) _ _
    (PE.trans (rl (δ (k ∘ (g ∘ f))) (corr k (g ∘ f)) (δ (g ∘ f)) (corr g f))
      (PE.trans (PE.cong₂ _+_ (exact k (g ∘ f)) (exact g f)) (rr (δ k) (δ (g ∘ f)) (δ g) (δ f))))
    where
    rl : ∀ P X Q Y → Q + (P + (X + Y)) ≡ (P + X) + (Q + Y)
    rl = solve-∀
    rr : ∀ a Q b c → (a + Q) + (b + c) ≡ Q + (a + (b + c))
    rr = solve-∀

  iterated : ∀ {W X Y Z} (k : Y ⇒ Z) (g : X ⇒ Y) (f : W ⇒ X) → δ (k ∘ (g ∘ f)) ≤ δ k + (δ g + δ f)
  iterated k g f = PE.subst (δ (k ∘ (g ∘ f)) ≤_) (iterated-exact k g f) (N.m≤m+n _ _)

  cocycle : ∀ {W X Y Z} (k : Y ⇒ Z) (g : X ⇒ Y) (f : W ⇒ X) → (k ∘ g) ∘ f ≡ k ∘ (g ∘ f) →
            corr k (g ∘ f) + corr g f ≡ corr (k ∘ g) f + corr k g
  cocycle k g f assoc = N.+-cancelˡ-≡ (δ (k ∘ (g ∘ f))) _ _ (PE.trans (iterated-exact k g f) (PE.sym other))
    where
    e3 : δ (k ∘ (g ∘ f)) + corr (k ∘ g) f ≡ δ (k ∘ g) + δ f
    e3 = PE.subst (λ t → δ t + corr (k ∘ g) f ≡ δ (k ∘ g) + δ f) assoc (exact (k ∘ g) f)
    other : δ (k ∘ (g ∘ f)) + (corr (k ∘ g) f + corr k g) ≡ δ k + (δ g + δ f)
    other = N.+-cancelˡ-≡ (δ (k ∘ g)) _ _
      (PE.trans (rl′ (δ (k ∘ (g ∘ f))) (corr (k ∘ g) f) (δ (k ∘ g)) (corr k g))
        (PE.trans (PE.cong₂ _+_ e3 (exact k g)) (rr′ (δ (k ∘ g)) (δ f) (δ k) (δ g))))
      where
      rl′ : ∀ P U R V → R + (P + (U + V)) ≡ (P + U) + (R + V)
      rl′ = solve-∀
      rr′ : ∀ R c a b → (R + c) + (a + b) ≡ R + (a + (b + c))
      rr′ = solve-∀
