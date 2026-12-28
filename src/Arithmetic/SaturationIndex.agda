{-# OPTIONS --safe --without-K #-}
-- A change of saturation basis preserves the index even when its
-- two coordinate spaces have different dimension expressions.
module Arithmetic.SaturationIndex where

import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.MatrixIndex using (Index; index; matrix-index; smith-order; add; _⊞_; module Quot)
open import Integer.Smith using (Result; smith)
open import Group.ExactIndex using (order; order-unique)
import Arithmetic.Saturation as Sat
open import Data.Integer.Base as ZI using ()

module Change {m n r t} {A : Matrix m n} (s : Split A r) (u : Split A t) where
  private
    module S = Split s
    module T = Split u

  coordinates : Matrix t r
  coordinates = T.P · S.J

  round-trip : ∀ X → (S.P · T.J) · (coordinates · X) ≋ X
  round-trip X = ≋-trans (·-assoc S.P T.J (coordinates · X))
    (≋-trans (·-cong {A = S.P} ≋-refl
      (≋-trans (·-cong {A = T.J} ≋-refl (·-assoc T.P S.J X))
        (T.recover (S.J · X) (S.include X))))
      (≋-trans (≋-sym (·-assoc S.P S.J X))
        (≋-trans (·-cong {B = X} S.retract ≋-refl) (·-identityˡ X))))

  commute : coordinates · S.F ≋ T.F
  commute = ≋-trans (·-assoc T.P S.J S.F)
    (≋-trans (·-cong {A = T.P} ≋-refl (≋-trans S.factor (≋-sym T.factor)))
      (≋-trans (≋-sym (·-assoc T.P T.J T.F))
        (≋-trans (·-cong {B = T.F} T.retract ≋-refl) (·-identityˡ T.F))))

  preserve : ∀ {X Y} → Quot._∼_ S.F X Y → Quot._∼_ T.F (coordinates · X) (coordinates · Y)
  preserve {Y = Y} (W , e) = W , ≋-trans (·-cong {A = coordinates} ≋-refl e)
    (≋-trans (add coordinates (S.F · W) Y)
      (λ i j → cong (ZI._+ (coordinates · Y) i j) (eq i j)))
    where
    eq : coordinates · (S.F · W) ≋ T.F · W
    eq = ≋-trans (≋-sym (·-assoc coordinates S.F W)) (·-cong {B = W} commute ≋-refl)

reindex : ∀ {m n r t h} {A : Matrix m n} (s : Split A r) (u : Split A t) →
  Index (Split.F s) h → Index (Split.F u) h
reindex s u (order f cover uniq) = order (λ i → U · f i) hit separate
  where
  module S = Split s
  module T = Split u
  module F = Change s u
  module G = Change u s
  U = F.coordinates
  V = G.coordinates

  hit : ∀ Y → ∃ λ i → Quot._∼_ T.F Y (U · f i)
  hit Y = let i , e = cover (V · Y)
              W , h = F.preserve {X = V · Y} {Y = f i} e
          in i , W , ≋-trans (≋-sym (G.round-trip Y)) h

  separate : ∀ i j → Quot._∼_ T.F (U · f i) (U · f j) → i ≡ j
  separate i j e = let W , h = G.preserve {X = U · f i} {Y = U · f j} e in
    uniq i j (W , ≋-trans (≋-sym (F.round-trip (f i))) (≋-trans h
      (λ a b → cong (λ z → (S.F · W) a b ZI.+ z) (F.round-trip (f j) a b))))

index-invariant : ∀ {m n r} {A : Matrix m n} (s : Split A r) (a : Result A) →
  index (Result.normal (smith (Split.F s))) ≡ index (Result.normal a)
index-invariant s a = order-unique (matrix-index (Split.F s) (Split.full s))
  (reindex (Sat.from-result a) s (smith-order a))
