{-# OPTIONS --safe --without-K #-}
-- Normalized Smith normal form.
--
-- The generic algorithm of `Algebra.EuclideanSmith` returns nonzero pivots,
-- but cannot choose among associates: over ℤ it may return −4 where 4 is
-- wanted. A `Normalizer` supplies, for each nonzero a, a unit u such that
-- u·a satisfies a chosen predicate P (over ℤ: positivity). Scaling the pivot
-- row by u is an invertible row operation, so it preserves equivalence; the
-- divisibility chain survives because u·a and a are associates.
--
-- `normalize` turns any Smith form into one whose pivots all satisfy P, and
-- `smith-normal` composes it with the algorithm.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. XIII, §4: the invariant
--   factors are determined up to units, and a choice of representative makes
--   them unique.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Level
module Algebra.EuclideanSmithNormal {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (P : CommutativeRing.Carrier R → Set)
  (P-cong : ∀ {x y} → CommutativeRing._≈_ R x y → P y → P x)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as Pr
open import Matrix.Base semiring
open import Matrix.Block R using (scale-rows; pick-p; pick-other)
open import Matrix.Equivalence R
open import Matrix.Corner R
import Algebra.EuclideanSmith R E M as S
open S using (_∥_)

-- For every nonzero a, a unit whose product with a satisfies P.
record Normalizer : Set (c Level.⊔ ℓ) where
  field
    scale : ∀ a → ¬ (a ≈ 0#) → Unit
    normal : ∀ a (a≢0 : ¬ (a ≈ 0#)) → P (unit (scale a a≢0) * a)
    normal-≢0 : ∀ a (a≢0 : ¬ (a ≈ 0#)) → ¬ (unit (scale a a≢0) * a ≈ 0#)
open Normalizer

-- A Smith form whose pivots all satisfy P.
data SmithP : ∀ {m n} → Matrix m n → Set (c Level.⊔ ℓ) where
  no-rows : ∀ {n} (A : Matrix 0 n) → SmithP A
  no-cols : ∀ {m} (A : Matrix m 0) → SmithP A
  zeros : ∀ {m n} (A : Matrix m n) → A ≋ O → SmithP A
  pivot : ∀ {m n} {A : Matrix (ℕ.suc m) (ℕ.suc n)} (d : Carrier) (B : Matrix m n) →
    ¬ (d ≈ 0#) → P d → A ≋ corner d B → (∀ i j → d ∥ B i j) → SmithP B → SmithP A

-- Forget the normalization.
forget : ∀ {m n} {A : Matrix m n} → SmithP A → S.Smith A
forget (no-rows A) = S.no-rows A
forget (no-cols A) = S.no-cols A
forget (zeros A z) = S.zeros A z
forget (pivot d B nz p e div s) = S.pivot d B nz e div (forget s)

module _ (N : Normalizer) where

  private
    -- Rearranging a product of two products.
    shuffle : ∀ a b x y → (a * b) * (x * y) ≈ (a * x) * (b * y)
    shuffle a b x y = begin
      (a * b) * (x * y)  ≈⟨ *-assoc a b (x * y) ⟩
      a * (b * (x * y))  ≈⟨ *-congˡ (sym (*-assoc b x y)) ⟩
      a * ((b * x) * y)  ≈⟨ *-congˡ (*-congʳ (*-comm b x)) ⟩
      a * ((x * b) * y)  ≈⟨ *-congˡ (*-assoc x b y) ⟩
      a * (x * (b * y))  ≈⟨ sym (*-assoc a x (b * y)) ⟩
      (a * x) * (b * y)  ∎
      where open import Relation.Binary.Reasoning.Setoid setoid

    -- An associate of a divisor is a divisor.
    ∥-unit : ∀ (u : Unit) {d x} → d ∥ x → (unit u * d) ∥ x
    ∥-unit u {d} {x} (y , e) = unit⁻¹ u * y , (begin
      x                                  ≈⟨ e ⟩
      d * y                              ≈⟨ sym (*-identityˡ (d * y)) ⟩
      1# * (d * y)                       ≈⟨ *-congʳ (sym (unit-right u)) ⟩
      (unit u * unit⁻¹ u) * (d * y)      ≈⟨ shuffle (unit u) (unit⁻¹ u) d y ⟩
      (unit u * d) * (unit⁻¹ u * y)      ∎)
      where open import Relation.Binary.Reasoning.Setoid setoid

    -- Scaling the first row of a corner scales the pivot. Each case is
    -- reflexivity: the index comparisons in `pick` evaluate.
    scale-corner : ∀ {m n} u d (B : Matrix m n) →
      scale-rows u Fin.zero (corner d B) ≋ corner (u * d) B
    scale-corner u d B Fin.zero Fin.zero = refl
    scale-corner u d B Fin.zero (Fin.suc j) = zeroʳ u
    scale-corner u d B (Fin.suc i) Fin.zero = refl
    scale-corner u d B (Fin.suc i) (Fin.suc j) = refl

  -- Every Smith form is equivalent to one whose pivots all satisfy P.
  normalize : ∀ {m n} (A : Matrix m n) → S.Smith A →
    Σ (Matrix m n) λ A′ → Equivalent A A′ × SmithP A′
  normalize A (S.no-rows .A) = A , refl-equivalent , no-rows A
  normalize A (S.no-cols .A) = A , refl-equivalent , no-cols A
  normalize A (S.zeros .A z) = A , refl-equivalent , zeros A z
  normalize A (S.pivot d B d≢0 e div s) with normalize B s
  ... | B′ , eqB , sB = corner (u * d) B′ , step , pivot (u * d) B′ ud≢0 (normal N d d≢0) ≋-refl div′ sB
    where
    Uu = scale N d d≢0
    u = unit Uu
    ud≢0 = normal-≢0 N d d≢0
    eqA : Equivalent A (corner d B′)
    eqA = eq-trans (equivalent-≋ refl-equivalent e) (corner-equivalent d eqB)
    step : Equivalent A (corner (u * d) B′)
    step = equivalent-≋ (eq-row-step (scale-row Uu Fin.zero) eqA) (scale-corner u d B′)
    div′ : ∀ i j → (u * d) ∥ B′ i j
    div′ i j = ∥-unit Uu (S.∥-cong (certificate eqB i j)
      (S.∥-sandwich d (left-factor eqB) B (right-factor eqB) div i j))

  -- Smith normal form with normalized pivots.
  record NormalResult {m n} (A : Matrix m n) : Set (c Level.⊔ ℓ) where
    field
      D : Matrix m n
      equivalent : Equivalent A D
      normal : SmithP D

  smith-normal : ∀ {m n} (A : Matrix m n) → NormalResult A
  smith-normal A with S.smith A
  ... | R with normalize (S.Result.D R) (S.Result.normal R)
  ...   | D′ , eq , sp = record
          { D = D′ ; equivalent = eq-trans (S.Result.equivalent R) eq ; normal = sp }

  -- The pivots of the output satisfy P.
  pivot-normal : ∀ {m n} {A : Matrix (ℕ.suc m) (ℕ.suc n)} → SmithP A →
    (A Fin.zero Fin.zero ≈ 0#) ⊎ P (A Fin.zero Fin.zero)
  pivot-normal (zeros A z) = inj₁ (z Fin.zero Fin.zero)
  pivot-normal (pivot d B nz p e div s) = inj₂ (Pp (e Fin.zero Fin.zero) p)
    where
    Pp = P-cong
