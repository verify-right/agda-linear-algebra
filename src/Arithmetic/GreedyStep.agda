{-# OPTIONS --safe --without-K #-}
-- One stage of greedy column flushing.
--
-- Fix n blocks. Block k carries a biorthogonal system F k (Arithmetic.BiorthogonalExtension), a new functional qs k
-- and a vector zs k with qs k (zs k) = 1 that the functionals of F k annihilate; this is the dual form of "the rows of
-- block k stay independent". The Schur functional ℓ_k(v) = qs k (res (F k) v) is affine along rays
-- (`schur-affine`) and equals 1 at zs k (`schur-fresh`). `Arithmetic.ColumnFlush.avoid` therefore gives a column u
-- with ℓ_k(u) ≠ 0 for all k as soon as n+1 distinct scalars exist, and `extend` then enlarges every F k by the pair
-- (qs k, d_k · res (F k) u), with d_k an explicit inverse of ℓ_k(u).
--
-- The number n of constraints is the number of blocks that still receive a row at this stage. The size hypothesis
-- of the stage is exactly "n+1 distinct scalars", that is |F| > n.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyStep {c ℓ ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Arithmetic.BiorthogonalExtension R V inv
open import Arithmetic.FlushState R V inv using (schur-affine; schur-fresh)
import Arithmetic.ColumnFlush R _≟_ inv as CF

ray : Vec → S → Vec → Vec
ray v s w = v +ᴹ ι s *ₗ w

-- upd keeps the functionals, hence linearity.
linall-upd : ∀ {q w L} → LinAll L → LinAll (upd q w L)
linall-upd [] = []
linall-upd (l ∷ ls) = l ∷ linall-upd ls

module _ (n : ℕ) (F : Fin n → List Pair) (qs : Fin n → Fun) (zs : Fin n → Vec)
         (lq : ∀ k → Lin (qs k)) (bio : ∀ k → Bio (F k)) (lin : ∀ k → LinAll (F k))
         (dual : ∀ k → qs k (zs k) ≈ 1#) (vanish : ∀ k → All (λ p → proj₁ p (zs k) ≈ 0#) (F k))
         (σ : Fin (suc n) → S) (distinct : CF.Distinct ι ray σ) where

  -- The extended system of block k after column u, with scale d.
  Out : Fin n → Vec → Carrier → Set _
  Out k u d = Bio ((qs k , d *ₗ res (F k) u) ∷ upd (qs k) (d *ₗ res (F k) u) (F k))
            × LinAll ((qs k , d *ₗ res (F k) u) ∷ upd (qs k) (d *ₗ res (F k) u) (F k))

  helper : ∀ k u → (Σ Carrier λ d → qs k (res (F k) u) * d ≈ 1#) → Σ Carrier (Out k u)
  helper k u (d , cd) = d , extend (lq k) (bio k) (lin k) u d cd
                          , lq k ∷ linall-upd {qs k} {d *ₗ res (F k) u} (lin k)

  -- The stage: a column u and, for every block, the extended system.
  stage : Σ Vec λ u → ∀ k → Σ Carrier (Out k u)
  stage with CF.avoid ι ray n 0ᴹ f aff nz σ distinct
    where
      f : Fin n → Vec → Carrier
      f k v = qs k (res (F k) v)
      aff : ∀ k → CF.Affine ι ray (f k)
      aff k v s w = schur-affine (lq k) (lin k) v (ι s) w
      nz : ∀ k → CF.Nonzero ι ray (λ _ → ⊤) (f k)
      nz k = zs k , tt , schur-fresh 1≢0 (lq k) (dual k) (vanish k)
  ... | u , good = u , λ k → helper k u (inv (good k))
