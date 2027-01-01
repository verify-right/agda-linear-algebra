{-# OPTIONS --safe --without-K #-}
-- Res(f, p) commutes with ring homomorphisms: h(Res_R(g, p)) = Res_S(g′, h∘p) when h∘g = g′.
--
-- The companion matrix C, the identity I and Horner evaluation p(C) are built from the ring
-- operations, so a ring homomorphism h : R → S maps them entrywise (`C-hom`, `ev-hom`);
-- the determinant commutes with h (`Matrix.Determinant.Hom.det-hom`). Hence
--   `res-hom`: h(Res_R(g, p)) = Res_S(g′, map h p) for g′ = h∘g pointwise.
-- Use: the resultant over a subfield F embeds into the resultant over an extension K.
-- Reference: Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b, Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean,
--   `RingHom.map_det`; S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §8.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Nat.Base using (ℕ)
module Matrix.ResultantHom {R S : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  {_⊕′_ _⊗′_ : S → S → S} {⊖′_ : S → S} {𝟘′ 𝟙′ : S}
  (isR : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (isS : IsCommutativeRing _≡_ _⊕′_ _⊗′_ ⊖′_ 𝟘′ 𝟙′)
  (h : R → S)
  (h-0 : h 𝟘 ≡ 𝟘′) (h-1 : h 𝟙 ≡ 𝟙′)
  (h-+ : ∀ a b → h (a ⊕ b) ≡ h a ⊕′ h b) (h-* : ∀ a b → h (a ⊗ b) ≡ h a ⊗′ h b)
  (h-- : ∀ a → h (⊖ a) ≡ ⊖′ h a)
  (m : ℕ) (g : ℕ → R) (g′ : ℕ → S) (hg : ∀ k → h (g k) ≡ g′ k)
  where

open import Data.Nat.Base using (suc)
open import Data.Fin.Base as F using (Fin; inject₁; fromℕ; toℕ)
open import Data.List.Base using (List; []; _∷_; map)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Polynomial.Base isR as PR
import Algebra.Polynomial.Base isS as PS
import Matrix.Companion PR.Ring m g as CR
import Matrix.Companion PS.Ring m g′ as CS
import Matrix.Evaluation isR CR.C as ER
import Matrix.Evaluation isS CS.C as ES
import Matrix.Resultant isR m g as ResR
import Matrix.Resultant isS m g′ as ResS
import Matrix.Determinant PR.Ring as DetR
import Matrix.Determinant PS.Ring as DetS

hom : IsRingHomomorphism (CommutativeRing.rawRing PR.Ring) (CommutativeRing.rawRing PS.Ring) h
hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = cong h } ; homo = h-+ }
        ; ε-homo = h-0 }
      ; *-homo = h-* }
    ; 1#-homo = h-1 }
  ; -‿homo = h-- }

open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid PS.Ring) using (sum-cong-≋)
import Matrix.Determinant.Hom PR.Ring PS.Ring h hom as DH

-- The identity matrix, the shift and the companion matrix commute with h.
I-hom : ∀ {n} (i j : Fin n) → h (ER.I i j) ≡ ES.I i j
I-hom F.zero F.zero = h-1
I-hom F.zero (F.suc j) = h-0
I-hom (F.suc i) F.zero = h-0
I-hom (F.suc i) (F.suc j) = I-hom i j

sh-hom : ∀ {X : Fin CR.n → Fin CR.n → R} {Y′ : Fin CS.n → Fin CS.n → S} →
  (∀ a b → h (X a b) ≡ Y′ a b) → ∀ i j → h (CR.sh X i j) ≡ CS.sh Y′ i j
sh-hom e F.zero j = h-0
sh-hom e (F.suc i) j = e (inject₁ i) j

C-hom : ∀ i j → h (CR.C i j) ≡ CS.C i j
C-hom i j = trans (h-+ _ _) (cong₂ _⊕′_ (sh-hom I-hom i j)
  (trans (h-* _ _) (cong₂ _⊗′_ (trans (h-- _) (cong ⊖′_ (hg _))) (I-hom CR.last j))))

-- p(C) commutes with h.
ev-hom : ∀ p i j → h (ER.ev p i j) ≡ ES.ev (map h p) i j
ev-hom [] i j = h-0
ev-hom (c ∷ p) i j = trans (h-+ _ _) (cong₂ _⊕′_
  (trans (h-* _ _) (cong (h c ⊗′_) (I-hom i j)))
  (trans (DH.sum-hom (λ l → CR.C i l ⊗ ER.ev p l j)) (sum-cong-≋ (λ l → trans (h-* _ _) (cong₂ _⊗′_ (C-hom i l) (ev-hom p l j))))))

-- h(Res(g, p)) = Res(g′, h∘p).
res-hom : ∀ p → h (ResR.res p) ≡ ResS.res (map h p)
res-hom p = trans (DH.det-hom (ER.ev p)) (DetS.det-cong (ev-hom p))
