{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
import Asymptotic.Order
module Asymptotic.Cancellation {c ℓ p} (R : CommutativeSemiring c ℓ)
  {_≼_ : Rel (CommutativeSemiring.Carrier R) p}
  (S : Asymptotic.Order.Strassen R _≼_) where

open CommutativeSemiring R hiding (zero)
open Asymptotic.Order R
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Algebra.Definitions.RawMonoid +-rawMonoid using (_×_)
private
  O = Strassen.compatible S
  module A = Operations O
open import Asymptotic.Preorder R O using (_≲_; compatible; lift)
open import Asymptotic.Strassen R S using (zero-reflect; reflect; dominate)
import Asymptotic.Flatten R O as F
import Tensor.Cancellation R _≲_ as C
private
  module W = Compatible compatible
  module K = C.WithUnit W.incl W.chain W.add W.mul W.bottom reflect dominate F.close

cancel-mul : ∀ {x y z} → (x * z) ≲ (y * z) → ¬ (z ≼ 0#) → x ≲ y
cancel-mul h nz = K.cancel-mul h λ e → nz (zero-reflect e)

private
  amortize : ∀ {x y z} → (x + z) ≲ (y + z) → ∀ t → (t × x) ≲ ((t × y) + z)
  amortize {x} {y} {z} h = B.amortize {x} {y} {z} (W.bottom z) h
    where
    import Tensor.CancellationBounds R _≲_ as T
    module B = T.Bounds W.incl W.chain W.add W.mul

open K public using (amortized-weak)

cancel-add-weak : ∀ {x y z} → (x + z) ≲ (y + z) → ¬ ¬ (x ≲ y)
cancel-add-weak {x} {y} {z} h = K.amortized-weak {x} {y} {z} (amortize h)

-- A nonzero target gives a direct bound without any stability input.
cancel-add-positive : ∀ {x y z} → (x + z) ≲ (y + z) → ¬ (y ≼ 0#) → x ≲ y
cancel-add-positive {x} {y} {z} h ny =
  K.amortized-nonzero {x} {y} {z} (λ e → ny (zero-reflect e)) (amortize h)

amortized : ∀ {x y z} → Dec (y ≼ 0#) → (¬ ¬ (x ≼ 0#) → x ≼ 0#) →
  (∀ t → (t × x) ≲ ((t × y) + z)) → x ≲ y
amortized {x} {y} {z} (no ny) stable h =
  K.amortized-nonzero {x} {y} {z} (λ e → ny (zero-reflect e)) h
amortized {x} {y} {z} (yes hy) stable h = lift (A.chain (stable λ nx →
  K.zero-case {x} {y} {z} h (lift hy) (λ e → nx (zero-reflect e))) (A.bottom y))

cancel-add : ∀ {x y z} → Dec (y ≼ 0#) → (¬ ¬ (x ≼ 0#) → x ≼ 0#) →
  (x + z) ≲ (y + z) → x ≲ y
cancel-add {x} {y} {z} test stable h = amortized {x} {y} {z} test stable (amortize h)

amortized-source : ∀ {x y z} → Dec (x ≼ 0#) →
  (∀ t → (t × x) ≲ ((t × y) + z)) → x ≲ y
amortized-source {y = y} (yes hx) h = lift (A.chain hx (A.bottom y))
amortized-source {x} {y} {z} (no nx) h =
  K.amortized-nonzero {x} {y} {z}
    (λ hy → K.zero-case {x} {y} {z} h hy (λ hx → nx (zero-reflect hx))) h

cancel-add-source : ∀ {x y z} → Dec (x ≼ 0#) → (x + z) ≲ (y + z) → x ≲ y
cancel-add-source {x} {y} {z} test h = amortized-source {x} {y} {z} test (amortize h)
