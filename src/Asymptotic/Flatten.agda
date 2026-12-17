{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
import Asymptotic.Order
module Asymptotic.Flatten {c ℓ p} (R : CommutativeSemiring c ℓ)
  {_≼_ : Rel (CommutativeSemiring.Carrier R) p}
  (O : Asymptotic.Order.Compatible R _≼_) where

open CommutativeSemiring R hiding (zero)
open Asymptotic.Order R
open Operations O
open import Data.Nat.Base as N using (ℕ; suc; zero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _,_)
open import Algebra.Properties.Semiring.Mult semiring using
  (_×_; ×-homo-1; ×-assocˡ; ×-congˡ; ×-congʳ)
open import Algebra.Properties.CommutativeSemiring.Exp R using (_^_; ^-assocʳ)
open import Asymptotic.Selection using (Schedule; schedule; module Select; Good)
open import Asymptotic.Rate using (half)
import Asymptotic.Preorder R O as A
import Asymptotic.Preorder R A.compatible as AA
import Relation.Binary.PropositionalEquality as E

from-blocks : ∀ {x y a} → Block x y 1 a → Good (Block x y) → A._≲_ x y
from-blocks {x} {y} {a} unit blocks = Select.select (Block x y) (incl (sym (×-homo-1 1#)))
  (λ {n} {m} {b} {d} → join {x} {y} {n} {m} {b} {d}) {a} unit blocks

private
  collapse : ∀ {x y} n m b d →
    Block (x ^ n) ((2 N.^ b) × (y ^ n)) m d →
    Block x y (n N.* m) (d N.+ b N.* m)
  collapse {x} {y} n m b d h = move (sym (^-assocʳ x n m)) h
    (trans (×-congʳ D (trans (copies-power B (y ^ n) m) (×-congʳ (B N.^ m) (^-assocʳ y n m))))
      (trans (×-assocˡ (y ^ (n N.* m)) D (B N.^ m))
        (×-congˡ {x = y ^ (n N.* m)} (E.trans (E.cong (D N.*_) (NP.^-*-assoc 2 b m))
          (E.sym (NP.^-distribˡ-+-* 2 d (b N.* m)))))))
    where
    D = 2 N.^ d
    B = 2 N.^ b

-- One outer block per precision suffices. Inner thresholds may depend on it.
diagonal : ∀ {x y} → Good (Operations.Block A.compatible x y) → Good (Block x y)
diagonal {x} {y} blocks q with blocks (q N.+ q)
... | n , b , pos , rate , schedule g hg h =
  let k , e = hg (q N.+ q)
      m = suc k
  in n N.* m , (g m N.+ b N.* m) , NP.*-mono-≤ pos (s≤s z≤n) ,
    half {q} {g m} {b N.* m}
      (NP.≤-trans (e m (NP.n≤1+n k)) (NP.≤-trans (NP.≤-reflexive (E.sym (NP.*-identityˡ m))) (NP.*-monoˡ-≤ m pos)))
      (NP.≤-trans (NP.≤-reflexive (E.sym (NP.*-assoc (q N.+ q) b m))) (NP.*-monoˡ-≤ m rate)) ,
    collapse {x} {y} n m b (g m) (h m)

-- A witness at exponent one handles every possible short remainder.
close : ∀ {x y} → (∃ λ b → Operations.Block A.compatible x y 1 b) →
  Good (Operations.Block A.compatible x y) → A._≲_ x y
close {x} {y} (b , schedule g hg h) blocks =
  from-blocks {x} {y} {g 1 N.+ b N.* 1} (collapse {x} {y} 1 1 b (g 1) (h 1))
    (diagonal {x} {y} blocks)

flatten : ∀ {x y} → AA._≲_ x y → A._≲_ x y
flatten {x} {y} (schedule f hf h) = close {x} {y} (f 1 , h 1) λ q →
  let k , e = hf q in suc k , f (suc k) , s≤s z≤n , e (suc k) (NP.n≤1+n k) , h (suc k)
