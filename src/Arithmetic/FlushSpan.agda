{-# OPTIONS --safe --without-K #-}
-- Spans of the dual vectors and invertibility of the column matrix U.
--
-- If the columns u_1,…,u_t generate G, every dual vector of the systems built by `extend` lies in Span G
-- (`extend-span`): the residual res L u = u − Σ q_s(u) w_s lies in Span G when u ∈ G and the old w_s do, and the
-- updated vectors w_s − q(w_s)·w are combinations of old ones and the new w.
--
-- Invertibility (`columns-span`). Let L be a biorthogonal system of linear functionals that separate points,
-- (x ≈ y whenever q x ≈ q y for all q in L), for instance the b coordinate functionals of K^b. Then v ≈ proj L v
-- for every v (by `proj-eval`), so v ∈ Span of the dual vectors. If these lie in Span G, the b columns generating G
-- span the whole space, that is, the matrix U with these columns is invertible.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)
open import Level using (_⊔_)

module Arithmetic.FlushSpan {c ℓ m ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) m ℓm)
  (let module K = CommutativeRing R)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Arithmetic.BiorthogonalExtension R V inv
open import Arithmetic.FlushState R V inv using (Span; span0; span+; span*; span≈; gen; Span-mono)

module _ {g} (G : Vec → Set g) where

  AllIn : List Pair → Set _
  AllIn = All (λ p → Span G (proj₂ p))

  proj-span : ∀ {L} u → AllIn L → Span G (proj L u)
  proj-span {[]} u [] = span0
  proj-span {(q , w) ∷ L} u (h ∷ hs) = span+ (span* (q u) h) (proj-span u hs)

  res-span : ∀ {L u} → Span G u → AllIn L → Span G (res L u)
  res-span {L} {u} hu hs = span+ hu (span* (- 1#) (proj-span u hs))

  upd-span : ∀ {q w L} → Span G w → AllIn L → AllIn (upd q w L)
  upd-span {q} hw [] = []
  upd-span {q} {w} hw (h ∷ hs) = span+ h (span* _ hw) ∷ upd-span hw hs

  -- The system produced by `extend` has its dual vectors in Span G.
  extend-span : ∀ {q L u} d → Span G u → AllIn L → AllIn ((q , d *ₗ res L u) ∷ upd q (d *ₗ res L u) L)
  extend-span {q} {L} {u} d hu hs = hw ∷ upd-span hw hs
    where hw = span* d (res-span hu hs)

  -- Completeness: a separating biorthogonal system with dual vectors in Span G forces Span G to be everything.
  columns-span : ∀ {L} → Bio L → LinAll L → AllIn L →
                 (∀ x y → All (λ p → proj₁ p x ≈ proj₁ p y) L → x ≈ᴹ y) → ∀ v → Span G v
  columns-span {L} b ls hs sep v =
    span≈ (sep (proj L v) v (proj-eval b ls v)) (proj-span v hs)
