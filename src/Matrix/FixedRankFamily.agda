{-# OPTIONS --safe --without-K #-}
-- Fixed-rank families and their specialization (report degen_semicontinu, T3, in minor form).
--
-- A family M over R with rank certificate r has a unit r × r minor and all (r+1) × (r+1) minors zero. Its
-- specialization along a ring homomorphism f into a nontrivial ring S has a nonzero r × r minor (`special-has-minor`) and
-- no nonzero (r+1) × (r+1) minor (`special-no-bigger-minor`): the rank, hence the kernel dimension n − r, is the same on
-- both fibres. Without the unit minor this fails: M = (t t) has generic rank 1 and special rank 0.
-- The intersection of two such kernels is the kernel of the stacked matrix, whose rank can only drop
-- (`Matrix.MinorLifting.has-minor-lifts`), so dim (U₀ ∩ V₀) ≥ dim (U_K ∩ V_K).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Relation.Nullary using (¬_)
open import Level using (_⊔_)
module Matrix.FixedRankFamily {a b ℓa ℓb} (R : CommutativeRing a ℓa) (S : CommutativeRing b ℓb)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f)
  (nontrivial : ¬ (CommutativeRing._≈_ S (CommutativeRing.1# S) (CommutativeRing.0# S))) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
module R = CommutativeRing R
module S = CommutativeRing S
open IsRingHomomorphism hom
open import Matrix.MinorLifting R S f hom using (minorR; minorS; minor-hom)

record Certificate {m n} (M : Fin m → Fin n → R.Carrier) (r : ℕ) : Set (a ⊔ ℓa) where
  field
    rows : Fin r → Fin m
    cols : Fin r → Fin n
    inv : R.Carrier
    unit : minorR M rows cols R.* inv R.≈ R.1#
    vanish : ∀ (i : Fin (suc r) → Fin m) (j : Fin (suc r) → Fin n) → minorR M i j R.≈ R.0#

special-has-minor : ∀ {m n r} (M : Fin m → Fin n → R.Carrier) (C : Certificate M r) →
  ∃ λ (i : Fin r → Fin m) → ∃ λ (j : Fin r → Fin n) → ¬ (minorS M i j S.≈ S.0#)
special-has-minor M C = rows , cols , λ z → nontrivial
  (S.trans (S.sym 1#-homo) (S.trans (S.sym (⟦⟧-cong unit)) (S.trans (*-homo _ inv)
    (S.trans (S.*-cong (minor-hom M rows cols) S.refl) (S.trans (S.*-cong z S.refl) (S.zeroˡ _))))))
  where open Certificate C

special-no-bigger-minor : ∀ {m n r} (M : Fin m → Fin n → R.Carrier) (C : Certificate M r) →
  ∀ (i : Fin (suc r) → Fin m) (j : Fin (suc r) → Fin n) → minorS M i j S.≈ S.0#
special-no-bigger-minor M C i j = S.trans (S.sym (minor-hom M i j)) (S.trans (⟦⟧-cong (Certificate.vanish C i j)) 0#-homo)
