{-# OPTIONS --safe --without-K #-}
module Asymptotic.Logic where

open import Asymptotic.Interval
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary using (¬_; yes; no)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (_,_; proj₂) renaming (_×_ to _∧_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Asymptotic.Order
import Asymptotic.Strassen
import Asymptotic.Preorder
import Asymptotic.Cancellation

module Law (R : CommutativeSemiring 0ℓ 0ℓ)
  {_≼_ : Rel (CommutativeSemiring.Carrier R) 0ℓ}
  (S : Asymptotic.Order.Strassen R _≼_) where
  open CommutativeSemiring R using (_+_)
  open Asymptotic.Preorder R (Asymptotic.Order.Strassen.compatible S) using (_≲_)
  Additive : Set
  Additive = ∀ {x y z} → (x + z) ≲ (y + z) → x ≲ y

Universal : Set₁
Universal = ∀ R {_≼_ : Rel (CommutativeSemiring.Carrier R) 0ℓ}
  (S : Asymptotic.Order.Strassen R _≼_) → Law.Additive R S

DNE : Set₁
DNE = ∀ {P : Set} → ¬ ¬ P → P

sufficient : DNE → Universal
sufficient dne R S h = dne (Asymptotic.Cancellation.cancel-add-weak R S h)

private
  open CommutativeSemiring I using (0#; 1#; _+_; +-rawMonoid)
  open import Algebra.Definitions.RawMonoid +-rawMonoid using (_×_)
  open Asymptotic.Order I

  copies : ∀ n → lo (n × 1#) ≡ n
  copies zero = refl
  copies (suc n) = cong suc (copies n)

  grow : ∀ n b → 1 ≤ lo b → n ≤ lo (n × b)
  grow zero b pos = z≤n
  grow (suc n) b pos = +-mono-≤ pos (grow n b pos)

  nonempty : ∀ b → 1 ≤ lo b → hi b ≢ 0
  nonempty b pos e with subst (1 ≤_) e (≤-trans pos (valid b))
  ... | ()

module Encode (P : Set) (nn : ¬ ¬ P) where
  _≼_ : Rel Interval 0ℓ
  a ≼ b = (lo a ≤ lo b) ∧ (hi b ≡ 0 → hi a ≢ 0 → P)

  private
    Tag : ℕ → ℕ → Set
    Tag a b = b ≡ 0 → a ≢ 0 → P

    step : ∀ a b d → Tag a b → Tag b d → Tag a d
    step a b d f g e ne with b ≟ 0
    ... | yes eq = f eq ne
    ... | no neq = g e neq

    import Data.Nat.Base as N
    plus : ∀ a b d → Tag b d → Tag (a N.+ b) (a N.+ d)
    plus zero b d f = f
    plus (suc a) b d f ()

    times : ∀ a b d → Tag b d → Tag (a N.* b) (a N.* d)
    times zero b d f e ne = ⊥-elim (ne refl)
    times (suc a) b d f e ne = f (m+n≡0⇒m≡0 d e)
      (λ eq → ne (trans (cong (suc a N.*_) eq) (*-zeroʳ (suc a))))

    positive : ∀ b → ¬ (b ≼ 0#) → 1 ≤ lo b
    positive b nb with lo b
    ... | zero = ⊥-elim (nn λ p → nb (z≤n , λ _ _ → p))
    ... | suc n = s≤s z≤n

  order : Strassen _≼_
  order = record
    { compatible = record
      { incl = λ (e , f) → ≤-reflexive e , λ h ne → ⊥-elim (ne (trans f h))
      ; chain = λ {a} {b} {d} (i , f) (j , g) →
          ≤-trans i j , step (hi a) (hi b) (hi d) f g
      ; add = λ a {b} {d} (i , f) → +-mono-≤ ≤-refl i , plus (hi a) (hi b) (hi d) f
      ; mul = λ a {b} {d} (i , f) → *-monoʳ-≤ (lo a) i , times (hi a) (hi b) (hi d) f
      ; bottom = λ a → z≤n , λ _ ne → ⊥-elim (ne refl)
      }
    ; natural = λ {i} {j} (h , _) →
        ≤-trans (≤-reflexive (sym (copies i))) (≤-trans h (≤-reflexive (copies j)))
    ; arch = λ a b nb →
        let r = suc (lo a)
            h = grow r b (positive b nb)
        in r , ≤-trans (n≤1+n (lo a)) h , λ e _ →
          ⊥-elim (nonempty (r × b) (≤-trans (s≤s z≤n) h) e)
    }

  recover : Law.Additive I order → P
  recover cancel = proj₂ (Asymptotic.Strassen.zero-reflect I order
    (cancel {w} {0#} {1#} (lift {w + 1#} {0# + 1#} (≤-refl , λ ()))) ) refl (λ ())
    where
    w = bounds 0 1 z≤n
    open Asymptotic.Preorder I (Strassen.compatible order) using (lift)

necessary : Universal → DNE
necessary u {P} nn = Encode.recover P nn (u I (Encode.order P nn))
