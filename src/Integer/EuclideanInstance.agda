{-# OPTIONS --safe --without-K #-}
-- ℤ as an effective Euclidean domain, so that the generic Smith normal form
-- of `Algebra.EuclideanSmith` applies to integer matrices.
--
-- Measure: the absolute value. Division with remainder is the standard
-- library's `_/_` and `_%_`, whose remainder satisfies 0 ≤ r < |b|.
-- The three measure conditions:
--   * ν respects equality (it is propositional on ℤ);
--   * |a| ≤ |a·b| for b ≠ 0, since |a·b| = |a|·|b|;
--   * a proper divisor is strictly smaller: if a = b·x with a ≠ 0 and
--     a ∤ b, then x is not a unit, so |x| ≥ 2 and |b| < |a|.
-- Reference: standard; Lang, Algebra, Ch. II, §5.
module Integer.EuclideanInstance where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; ∣_∣; _*_; _+_; NonZero)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_/_; _%_; a≡a%n+[a/n]*n; n%d<d; 0≤n%d)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong)
open import Algebra.EuclideanDomain ZP.+-*-commutativeRing using (Euclidean)
open import Algebra.EuclideanMeasure ZP.+-*-commutativeRing

private
  ℤring = ZP.+-*-commutativeRing

  nonzero : ∀ {b} → ¬ (b ≡ + 0) → NonZero b
  nonzero {+ zero} ne = ⊥-elim (ne refl)
  nonzero {+ suc n} _ = _
  nonzero { -[1+ n ] } _ = _

euclidean : Euclidean
euclidean = record
  { ν = ∣_∣
  ; zero? = λ x → x ZP.≟ + 0
  ; divmod = λ a b b≢0 →
      let instance _ = nonzero b≢0
      in (a / b) , (+ (a % b))
       , trans (a≡a%n+[a/n]*n a b)
           (trans (ZP.+-comm (+ (a % b)) ((a / b) * b))
             (cong (_+ (+ (a % b))) (ZP.*-comm (a / b) b)))
       , inj₂ (remainder-bound a b)
  }
  where
  remainder-bound : ∀ a b {{_ : NonZero b}} → ∣ + (a % b) ∣ < ∣ b ∣
  remainder-bound a b = n%d<d a b

-- The measure conditions.
measure : Measure euclidean
measure = record
  { ν-cong = λ e → cong ∣_∣ e
  ; ν-mul = mul
  ; strict = smaller
  }
  where
  mul : ∀ a b → ¬ (a ≡ + 0) → ¬ (b ≡ + 0) → ∣ a ∣ ≤ ∣ a * b ∣
  mul a b a≢0 b≢0 = P.subst (∣ a ∣ ≤_) (sym (ZP.∣i*j∣≡∣i∣*∣j∣ a b))
    (NP.m≤m*n ∣ a ∣ ∣ b ∣ {{nz}})
    where
    nz : ℕ.NonZero ∣ b ∣
    nz with ∣ b ∣ in eq
    ... | zero = ⊥-elim (b≢0 (ZP.∣i∣≡0⇒i≡0 eq))
    ... | suc _ = _
  -- |b| is nonzero: otherwise a = b·x = 0.
  b-nonzero : ∀ a b x → a ≡ b * x → ¬ (a ≡ + 0) → ℕ.NonZero ∣ b ∣
  b-nonzero a (+ zero) x a≡bx a≢0 = ⊥-elim (a≢0 (trans a≡bx (ZP.*-zeroˡ x)))
  b-nonzero a (+ suc _) x _ _ = _
  b-nonzero a -[1+ _ ] x _ _ = _

  -- With |x| ≥ 2 the product is strictly larger.
  grow : ∀ a b x k → a ≡ b * x → ∣ x ∣ ≡ ℕ.suc (ℕ.suc k) → ¬ (a ≡ + 0) → ∣ b ∣ < ∣ a ∣
  grow a b x k a≡bx eqx a≢0 = P.subst (∣ b ∣ <_)
    (sym (trans (cong ∣_∣ a≡bx) (trans (ZP.∣i*j∣≡∣i∣*∣j∣ b x) (cong (∣ b ∣ ℕ.*_) eqx))))
    (NP.m<m*n ∣ b ∣ (ℕ.suc (ℕ.suc k)) {{b-nonzero a b x a≡bx a≢0}} (s≤s (s≤s z≤n)))

  smaller : ∀ {a b} → ¬ (a ≡ + 0) → (∃ λ x → a ≡ b * x) → ¬ (∃ λ y → b ≡ a * y) → ∣ b ∣ < ∣ a ∣
  smaller {a} {b} a≢0 (+ zero , a≡bx) nd = ⊥-elim (a≢0 (trans a≡bx (ZP.*-zeroʳ b)))
  smaller {a} {b} a≢0 (+ suc zero , a≡bx) nd =
    ⊥-elim (nd (+ 1 , trans (trans (sym (ZP.*-identityʳ b)) (sym a≡bx)) (sym (ZP.*-identityʳ a))))
  smaller {a} {b} a≢0 (+ suc (suc k) , a≡bx) nd = grow a b (+ suc (suc k)) k a≡bx refl a≢0
  smaller {a} {b} a≢0 ( -[1+ zero ] , a≡bx) nd =
    ⊥-elim (nd ( -[1+ 0 ] , sym (trans (cong (_* -[1+ 0 ]) a≡bx)
      (trans (ZP.*-assoc b -[1+ 0 ] -[1+ 0 ]) (ZP.*-identityʳ b)))))
  smaller {a} {b} a≢0 ( -[1+ suc k ] , a≡bx) nd = grow a b -[1+ suc k ] k a≡bx refl a≢0

------------------------------------------------------------------------
-- The generic algorithm, instantiated at ℤ.

open import Algebra.EuclideanSmith ZP.+-*-commutativeRing euclidean measure public
  using (smith; Smith; Result; D; equivalent; normal; off-diagonal; chain)
