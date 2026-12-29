{-# OPTIONS --safe --without-K #-}
-- Incidence matrices are unit-minored over every ring receiving ℤ.
--
-- `Matrix.IncidenceMinors.incidence-minors` shows every minor of the oriented incidence matrix over ℤ is
-- 0 or ±1 for injective row sets.  A minor with a repeated row vanishes (`Matrix.Adjugate.repeated-rows`), so
-- for every pair of words J, K the minor is 0 or ±1, and a ring homomorphism f : ℤ → S carries it to 0 or a
-- unit of S (`Matrix.Determinant.Hom.det-hom`).  This is the hypothesis `UnitMinored` of
-- `Matrix.UnitMinorInverse`, for the oriented incidence matrix of any directed multigraph (cycles included).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Integer.Base using (ℤ; -_; 0ℤ; 1ℤ)
module Matrix.IncidenceUnitMinored {b ℓb} (S : CommutativeRing b ℓb) (f : ℤ → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing +-*-commutativeRing) (CommutativeRing.rawRing S) f) where

open CommutativeRing S hiding (zero; -_)
open IsRingHomomorphism hom
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (_<_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?; _≟_; <-cmp; _<?_)
open import Data.Vec.Base using (lookup; map)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ-syntax; ∃; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.IncidenceMinors using (Small; neg; nil; pos; incidence; incidence-minors; Injection)
open import Matrix.Determinant.Hom +-*-commutativeRing S f hom using (det-hom)
open import Matrix.Determinant S using (det)
import Matrix.Determinant +-*-commutativeRing as DetZ
open import Matrix.CauchyBinet S using (restrict)
open import Matrix.Adjugate S using (repeated-rows)
open import Matrix.Compound S using (Word; minor; minor-det)
open import Matrix.UnitMinorInverse S using (Unit; UnitMinored)

private variable m n d : ℕ

small-image : ∀ {x} → Small x → f x ≈ 0# ⊎ Unit (f x)
small-image nil = inj₁ 0#-homo
small-image pos = inj₂ (1# , trans (*-identityˡ _) 1#-homo)
small-image neg = inj₂ (f (- 1ℤ) , trans (sym (*-homo (- 1ℤ) (- 1ℤ))) (trans (⟦⟧-cong P.refl) 1#-homo))

-- Either two positions of J agree, or J is injective.
split : (J : Fin d → Fin m) → (∃ λ i → ∃ λ j → (i < j) × (J i ≡ J j)) ⊎ Injection J
split J with any? (λ i → any? (λ j → (i <? j) ×? (J i ≟ J j)))
... | yes (i , j , i<j , e) = inj₁ (i , j , i<j , e)
... | no none = inj₂ inj
  where
  inj : Injection J
  inj {i} {j} e with <-cmp i j
  ... | tri< i<j _ _ = ⊥-elim (none (i , j , i<j , e))
  ... | tri≈ _ eq _ = eq
  ... | tri> _ _ j<i = ⊥-elim (none (j , i , j<i , P.sym e))

private
  image : (A : Fin m → Fin n → ℤ) (J : Word m d) (K : Word n d) → minor (λ i j → f (A i j)) J K ≈
    f (DetZ.det (λ a b → A (lookup J a) (lookup K b)))
  image A J K = trans (minor-det (λ i j → f (A i j)) J K)
    (sym (det-hom (λ a b → A (lookup J a) (lookup K b))))

  transport : ∀ {x y} → x ≈ y → x ≈ 0# ⊎ Unit x → y ≈ 0# ⊎ Unit y
  transport e (inj₁ z) = inj₁ (trans (sym e) z)
  transport e (inj₂ (u , h)) = inj₂ (u , trans (*-congˡ (sym e)) h)

-- An integer matrix whose minors on injective row sets are 0 or ±1 is unit-minored in S.
unit-minored-of-small : (A : Fin m → Fin n → ℤ) →
  (∀ {k} (v : Fin k → Fin m) → Injection v → (e : Fin k → Fin n) →
    Small (DetZ.det (λ i j → A (v i) (e j)))) →
  UnitMinored (λ i j → f (A i j))
unit-minored-of-small A small J K with split (lookup J)
... | inj₂ inj = transport (sym (image A J K)) (small-image (small (lookup J) inj (lookup K)))
... | inj₁ (i , j , i<j , e) = inj₁ (repeated-rows (λ r → restrict K (A′ r)) J i<j e)
  where A′ = λ r c → f (A r c)

-- Every minor of the image of the oriented incidence matrix is 0 or a unit.
incidence-unit-minored : (src dst : Fin n → Fin m) →
  UnitMinored (λ i j → f (incidence src dst i j))
incidence-unit-minored src dst = unit-minored-of-small (incidence src dst) (incidence-minors src dst)
