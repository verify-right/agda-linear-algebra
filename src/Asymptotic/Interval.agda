{-# OPTIONS --safe --without-K #-}
module Asymptotic.Interval where

open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; _≤_; _+_; _*_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂)

record Interval : Set where
  constructor bounds
  field
    lo hi : ℕ
    valid : lo ≤ hi
open Interval public

private
  _∼_ : Interval → Interval → Set
  a ∼ b = lo a ≡ lo b × hi a ≡ hi b

  combine : (op : ℕ → ℕ → ℕ) →
    (∀ {i j k l} → i ≤ j → k ≤ l → op i k ≤ op j l) → Interval → Interval → Interval
  combine op mono a b = bounds (op (lo a) (lo b)) (op (hi a) (hi b)) (mono (valid a) (valid b))

  congr : (op : ℕ → ℕ → ℕ) → ∀ {a b d e : Interval} → a ∼ b → d ∼ e →
    (op (lo a) (lo d) ≡ op (lo b) (lo e)) × (op (hi a) (hi d) ≡ op (hi b) (hi e))
  congr op (p , q) (r , s) = cong₂ op p r , cong₂ op q s

I : CommutativeSemiring 0ℓ 0ℓ
I = record
  { Carrier = Interval
  ; _≈_ = _∼_
  ; _+_ = combine _+_ +-mono-≤
  ; _*_ = combine _*_ *-mono-≤
  ; 0# = bounds 0 0 z≤n
  ; 1# = bounds 1 1 (s≤s z≤n)
  ; isCommutativeSemiring = record
    { *-comm = λ a b → *-comm (lo a) (lo b) , *-comm (hi a) (hi b)
    ; isSemiring = record
      { zero = (λ a → refl , refl) , λ a → *-zeroʳ (lo a) , *-zeroʳ (hi a)
      ; isSemiringWithoutAnnihilatingZero = record
        { +-isCommutativeMonoid = record
          { comm = λ a b → +-comm (lo a) (lo b) , +-comm (hi a) (hi b)
          ; isMonoid = record
            { identity = (λ a → refl , refl) , λ a → +-identityʳ (lo a) , +-identityʳ (hi a)
            ; isSemigroup = record
              { assoc = λ a b d → +-assoc (lo a) (lo b) (lo d) , +-assoc (hi a) (hi b) (hi d)
              ; isMagma = record
                { ∙-cong = λ {a} {b} {d} {e} → congr _+_ {a} {b} {d} {e}
                ; isEquivalence = record
                  { refl = refl , refl
                  ; sym = λ (p , q) → sym p , sym q
                  ; trans = λ (p , q) (r , s) → trans p r , trans q s
                  }
                }
              }
            }
          }
        ; *-cong = λ {a} {b} {d} {e} → congr _*_ {a} {b} {d} {e}
        ; *-assoc = λ a b d → *-assoc (lo a) (lo b) (lo d) , *-assoc (hi a) (hi b) (hi d)
        ; *-identity = (λ a → *-identityˡ (lo a) , *-identityˡ (hi a)) ,
                        λ a → *-identityʳ (lo a) , *-identityʳ (hi a)
        ; distrib = (λ a b d → *-distribˡ-+ (lo a) (lo b) (lo d) , *-distribˡ-+ (hi a) (hi b) (hi d)) ,
                     λ a b d → *-distribʳ-+ (lo a) (lo b) (lo d) , *-distribʳ-+ (hi a) (hi b) (hi d)
        }
      }
    }
  }
