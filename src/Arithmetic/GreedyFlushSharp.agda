{-# OPTIONS --safe --without-K #-}
-- Greedy flushing with c₊ + 1 scalars, where c₊ is the number of nonzero blocks.
--
-- `Arithmetic.GreedyFlush` needs, at step t, length(actives t) + 1 distinct scalars. For blocks without an identity
-- block this is at most c₊ + 1 with c₊ = #{i | 0 < rᵢ}, because the active blocks at step t are among those at step 0.
-- This module proves that bound and obtains the flush for a single list of c₊ + 1 distinct scalars, that is |F| > c₊.
-- It is the sharper count of the identity-free flush; the reported Lemma 3.4 uses |F| > R with R = Σ rᵢ ≥ c₊.
--
-- Not covered: completing the run to a basis of K^b. That needs one further step per t ≥ maxᵢ rᵢ with the identity
-- functional as the only constraint, and a proof that b independent columns span (see `Arithmetic.FlushFresh`
-- for the reflection of freshness).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyFlushSharp {c ℓ ℓm ℓa} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (A : LeftModule (CommutativeRing.ring R) 0ℓ ℓa)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s; _<_)
open import Data.Nat.Properties using (≤-trans; n≤1+n)
open import Data.Fin.Base using (Fin; inject≤)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; []; _∷_; length; filter; allFin)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable using (_because_; yes; no)
open import Data.Nat.Properties using (_<?_)
import Data.Empty
open import Relation.Nullary.Decidable using (Dec)
import Arithmetic.ColumnFlush R _≟_ inv as CF
import Arithmetic.GreedyStepList R V _≟_ inv 1≢0 S ι as GS
import Arithmetic.GreedyIterate R V _≟_ inv 1≢0 S ι (LeftModule.Carrierᴹ A) as GI
import Arithmetic.GreedyFlush R V A _≟_ inv 1≢0 S ι as GFl
open GI using (Blocks)

module _ (B : Blocks) where
  open Blocks B

  -- Number of nonzero blocks.
  c₊ : ℕ
  c₊ = length (GI.actives B 0)

  private
    mono : ∀ {P Q : Fin n → Set} (P? : ∀ i → Dec (P i)) (Q? : ∀ i → Dec (Q i)) → (∀ i → P i → Q i) →
      ∀ xs → length (filter P? xs) ≤ length (filter Q? xs)
    mono P? Q? sub [] = z≤n
    mono P? Q? sub (x ∷ xs) with P? x | Q? x
    ... | yes p | yes _ = s≤s (mono P? Q? sub xs)
    ... | yes p | no ¬q = Data.Empty.⊥-elim (¬q (sub x p))
    ... | no _ | yes _ = ≤-trans (mono P? Q? sub xs) (n≤1+n _)
    ... | no _ | no _ = mono P? Q? sub xs

  -- Later steps constrain no more blocks than step 0.
  actives-≤-c₊ : ∀ t → length (GI.actives B t) ≤ c₊
  actives-≤-c₊ t = mono (λ i → t <? r i) (λ i → 0 <? r i) (λ i t<r → ≤-trans (s≤s z≤n) t<r) (allFin n)

  -- One list of c₊ + 1 distinct scalars serves every step.
  uniform-scal : Σ (Fin (suc c₊) → S) (CF.Distinct ι GS.ray) →
    ∀ t → Σ (Fin (suc (length (GI.actives B t))) → S) (CF.Distinct ι GS.ray)
  uniform-scal (σ , d) t = (λ i → σ (inject≤ i (s≤s (actives-≤-c₊ t)))) ,
    λ i j e → Fin.inject≤-injective (s≤s (actives-≤-c₊ t)) (s≤s (actives-≤-c₊ t)) i j (d _ _ e) 

  -- Sharp flush: the columns of the run for t ≥ every rᵢ, with |F| > c₊.
  module _ (scal : Σ (Fin (suc c₊) → S) (CF.Distinct ι GS.ray)) (t : ℕ) (rt : ∀ i → r i ≤ t) where
    greedy-flush-sharp = GFl.columns B (uniform-scal scal) t rt
    greedy-flush-sharp-spans = GFl.flush-spans B (uniform-scal scal) t rt
