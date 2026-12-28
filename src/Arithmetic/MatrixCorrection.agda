{-# OPTIONS --safe --without-K #-}
-- Saturation indices for A followed by B. All ambient lattices and
-- quotient representatives are computed from the matrices.
module Arithmetic.MatrixCorrection where

open import Data.Nat.Base using (ℕ; suc; _*_; _+_)
open import Data.Nat.Primality using (Prime)
import Data.Integer.Properties as Z
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Result; smith)
open import Arithmetic.Saturation using (Split; split; basis; full-compose)
open import Arithmetic.MatrixIndex using (columns; module C; action; Index; index; matrix-index)
open import Group.ExactIndex using (Order; order)
import Group.IndexSequence
import Arithmetic.IndexCorrection
open import Arithmetic.SaturationIndex using (index-invariant)

size : ∀ {m n} → Matrix m n → ℕ
size F = index (Result.normal (smith F))

module Coordinates {l m n r t} {A : Matrix m n} (B : Matrix l m)
  (s : Split A r) (u : Split (B · Split.J s) t) where
  private
    module S = Split s
    module T = Split u
    F = S.F
    G = T.F
    module Seq = Group.IndexSequence (C.group n) (columns r) (columns t) (action F) (action G)

  -- B(im A) and B(sat(im A)) have the same saturation.
  composite : Split (B · A) t
  composite = split T.J T.P (G · F) T.retract
    (≋-trans (≋-sym (·-assoc T.J G F))
      (≋-trans (·-cong {B = F} T.factor ≋-refl)
        (≋-trans (·-assoc B S.J F) (·-cong {A = B} ≋-refl S.factor))))
    (full-compose {B = G} {F} T.full S.full)

  source-index outer-index target-index : ℕ
  source-index = size F
  outer-index = size G
  target-index = size (G · F)

  private
    source : Order Seq.Source.quotient source-index
    source = matrix-index F S.full

    outer : Order Seq.Outer.quotient outer-index
    outer = matrix-index G T.full

    -- The quotient sequence acts by G(Fx). The Smith solver acts by (GF)x.
    reassociate : ∀ {h} → Index (G · F) h → Order Seq.Target.quotient h
    reassociate (order f cover uniq) = order f hit separate
      where
      open import Data.Product.Base using (∃; _,_)
      open import Data.Integer.Base as ZI using ()
      open import Relation.Binary.PropositionalEquality using (cong)
      hit : ∀ Y → ∃ λ i → Seq.Target._∼_ Y (f i)
      hit Y = let i , X , e = cover Y in i , X ,
        λ a b → trans (e a b) (cong (ZI._+ f i a b) (·-assoc G F X a b))
      separate : ∀ i j → Seq.Target._∼_ (f i) (f j) → i ≡ j
      separate i j (X , e) = uniq i j (X ,
        λ a b → trans (e a b) (cong (ZI._+ f j a b) (sym (·-assoc G F X a b))))

    target : Order Seq.Target.quotient target-index
    target = reassociate (matrix-index (G · F) (Split.full composite))

    module Counts = Seq.Indices source target outer

  open Counts public using (representatives; index-law; ratio; ratio-correct)
    renaming (correction-index to kernel-index)

  -- The product of nonzero pivots is independent of the chosen bases.
  smith-law : size (B · A) * kernel-index ≡ size (B · S.J) * size A
  smith-law = trans (cong₂ _*_ (sym (index-invariant composite (smith (B · A)))) refl)
    (trans index-law (cong₂ _*_ (index-invariant u (smith (B · S.J))) (index-invariant s (smith A))))
    where open import Relation.Binary.PropositionalEquality using (refl)

  module Local (q : ℕ) (prime : Prime (suc (suc q))) where
    open Arithmetic.IndexCorrection q prime using (local-length; kernel-correction)

    length-law : local-length target + local-length representatives ≡ local-length outer + local-length source
    length-law = kernel-correction Seq.source-sequence Seq.target-sequence representatives source (proj₂ Counts.middle) target outer

module Compute {l m n} (A : Matrix m n) (B : Matrix l m) where
  private
    s = proj₂ (basis (smith A))
    u = proj₂ (basis (smith (B · Split.J s)))
  open Coordinates B s u public
