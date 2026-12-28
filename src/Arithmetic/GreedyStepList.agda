{-# OPTIONS --safe --without-K #-}
-- The choice step of greedy flushing over an arbitrary list of constrained blocks.
--
-- `Arithmetic.GreedyStep.stage` handles n blocks that all receive a row. In the iterated greedy, block i receives
-- a row at step t only while t < rᵢ, so the constrained blocks form a sublist ks of all blocks. The constraints are
-- the Schur functionals ℓ_k(v) = qs k (res (F k) v), k ∈ ks. They are affine along rays and nonzero at zs k
-- (`Arithmetic.FlushState`), so `Arithmetic.ColumnFlush.avoid` yields a column u with ℓ_k(u) ≠ 0 for every k ∈ ks
-- as soon as length ks + 1 distinct scalars are available, that is |F| > length ks.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyStepList {c ℓ ℓm} (R : CommutativeRing c ℓ)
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
open import Data.List.Base using (List; []; _∷_; length; lookup)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Arithmetic.BiorthogonalExtension R V inv
open import Arithmetic.FlushState R V inv using (schur-affine; schur-fresh)
import Arithmetic.ColumnFlush R _≟_ inv as CF

ray : Vec → S → Vec → Vec
ray v s w = v +ᴹ ι s *ₗ w

all-lookup : ∀ {a p} {A : Set a} {P : A → Set p} (ks : List A) → (∀ j → P (lookup ks j)) → All P ks
all-lookup [] f = []
all-lookup (k ∷ ks) f = f Fin.zero ∷ all-lookup ks (λ j → f (Fin.suc j))
  where import Data.Fin.Base as Fin

module _ {I : Set} (ks : List I) (qs : I → Fun) (zs : I → Vec) (F : I → List Pair)
         (lq : ∀ k → k ∈ ks → Lin (qs k)) (lin : ∀ k → k ∈ ks → LinAll (F k))
         (dual : ∀ k → k ∈ ks → qs k (zs k) ≈ 1#)
         (vanish : ∀ k → k ∈ ks → All (λ p → proj₁ p (zs k) ≈ 0#) (F k))
         (σ : Fin (suc (length ks)) → S) (distinct : CF.Distinct ι ray σ) where

  -- A column outside the kernel of every Schur functional of the constrained blocks.
  stageL : Σ Vec λ u → ∀ k → k ∈ ks → ¬ (qs k (res (F k) u) ≈ 0#)
  stageL with CF.avoid ι ray (length ks) 0ᴹ f aff nz σ distinct
    where
      kj : ∀ j → lookup ks j ∈ ks
      kj = ∈-lookup
      f : Fin (length ks) → Vec → Carrier
      f j v = qs (lookup ks j) (res (F (lookup ks j)) v)
      aff : ∀ j → CF.Affine ι ray (f j)
      aff j v s w = schur-affine (lq _ (kj j)) (lin _ (kj j)) v (ι s) w
      nz : ∀ j → CF.Nonzero ι ray (λ _ → ⊤) (f j)
      nz j = zs (lookup ks j) , tt , schur-fresh 1≢0 (lq _ (kj j)) (dual _ (kj j)) (vanish _ (kj j))
  ... | u , good = u , λ k k∈ → All.lookup (all-lookup ks (λ j → good j)) k∈
