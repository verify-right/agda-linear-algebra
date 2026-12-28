{-# OPTIONS --safe --without-K #-}
-- Greedy flushing, assembled: iterated choice (Arithmetic.GreedyIterate) followed by the span argument
-- (Arithmetic.GreedyFlushSpan).
--
-- Take blocks i : Fin n with rows (qᵢₛ, zᵢₛ, Pᵢₛ), s < rᵢ, linear maps Mᵢ with a relative factorization
-- (`GreedyFlushSpan.Factorization`), and run the greedy for t ≥ every rᵢ steps. Then:
--   * `columns`: the columns of block i are the first rᵢ columns u₀,…,u_{rᵢ−1} of the run;
--   * `flush-spans`: every Mᵢ v lies in the span of { Mⱼ u_s : s < rⱼ }, that is, the flushed columns span the sum of the
--     images; the reverse inclusion is trivial;
--   * `flush-complete`: if one block's functionals separate points (an identity block with the coordinate functionals of
--     K^b and rᵢ = b), its b columns, which are the columns of the whole run, span V; this is the invertibility of U.
--
-- Field size. Step t needs `length (actives B t) + 1` distinct scalars (`scal`): at most one more than the number of
-- blocks with t < rᵢ, including the identity block, which is constrained at every step t < b. For t ≥ 1 this is ≤ R when
-- R = Σ rᵢ over the non-identity blocks and some rᵢ ≥ 1. At t = 0 it is c₊ + 1 with c₊ = #{rᵢ > 0}, so the hypothesis
-- |F| > R (as in the reported Lemma 3.4) is not obtained, only |F| > R + 1 when all rᵢ = 1. Closing the gap needs the
-- identity functional q₀ to coincide with some q_{i,0} so that the stage at t = 0 constrains c₊ blocks only; that merge is
-- not formalized here.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyFlush {c ℓ ℓm ℓa} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (A : LeftModule (CommutativeRing.ring R) 0ℓ ℓa)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open CommutativeRing R using (_≈_)
open LeftModule V renaming (Carrierᴹ to Vec)
private module Am = LeftModule A
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; _++_; length)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Arithmetic.BiorthogonalExtension R V inv using (Fun)
import Arithmetic.FlushState R V inv as FV
import Arithmetic.FlushState R A inv as FA
import Arithmetic.ColumnFlush R _≟_ inv as CF
import Arithmetic.GreedyStepList R V _≟_ inv 1≢0 S ι as GS
import Arithmetic.GreedyIterate R V _≟_ inv 1≢0 S ι Am.Carrierᴹ as GI
import Arithmetic.GreedyFlushSpan R V A _≟_ inv 1≢0 S ι as GF
open GI using (Blocks; Mem; canon)
open GF using (LinMap)

module _ (B : Blocks)
  (scal : ∀ t → Σ (Fin (ℕ.suc (length (GI.actives B t))) → S) (CF.Distinct ι GS.ray))
  (t : ℕ) (let open Blocks B) (rt : ∀ i → r i ≤ t) where

  -- The greedy run and the final state of every block.
  columns : ∀ i → Σ (GI.Blk B i (r i)) λ b → Σ (List Vec) λ p → GI.Run.us (GI.run B scal t) ≡ p ++ GI.Blk.ls b
  columns i = GI.final B scal t i (rt i)

  private bf = λ i → proj₁ (columns i)

  module _ (M : Fin n → Vec → Am.Carrierᴹ) (LM : ∀ i → LinMap (M i)) where

    -- Every image of every block lies in the span of the flushed columns.
    flush-spans : GF.Factorization B bf M LM → ∀ i v → FA.Span (GF.Flushed B bf M LM) (M i v)
    flush-spans = GF.flushed-spans B bf M LM

  -- The columns of a block with separating functionals span V.
  flush-complete : ∀ i → (∀ x y → All (λ p → p .proj₁ x ≈ p .proj₁ y) (canon B i (r i)) → x ≈ᴹ y) →
                   ∀ v → FV.Span (Mem B (GI.Blk.ls (bf i))) v
  flush-complete = GF.columns-complete B bf
