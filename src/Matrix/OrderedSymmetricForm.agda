{-# OPTIONS --safe --without-K #-}
-- Symmetric bilinear forms over a discrete ordered field, with Q x = B x x.
--
-- `DiscreteOrderedField`: a commutative ring with an order in the sense of
-- `Probability.Order.Ordered` that is total and antisymmetric, decidable
-- equality, 1 ≠ 0 and inverses of nonzero elements. The order is then
-- decidable. The ordered structures of agda-convex-geometry
-- (`Arithmetic.OrderedDomain`, no inverses) and agda-curves belong to
-- libraries that depend on this one, so they cannot be imported here.
--
--   radical-neg            : Q x = 0, B x y ≠ 0, Q y ≥ 0 give a vector v with Q v < 0
--   psd-radical            : Q ≥ 0 and Q x = 0 imply B x y = 0
--   psd-cauchy-schwarz     : Q ≥ 0 implies (B x y)² ≤ Q x · Q y
--   reverse-cauchy-schwarz : Q ≤ 0 on ker u and Q x > 0 imply Q x · Q y ≤ (B x y)²
--   no-positive-plane-reverse : if Q is positive definite on no pair of vectors
--                            then Q x > 0 implies Q x · Q y ≤ (B x y)²
-- No basis, dimension, eigenvalues or nondegeneracy.
-- References: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, §5.1 (Cauchy–Schwarz). The reverse inequality is
-- the one satisfied by forms of Lorentzian signature; see P. Brändén,
-- J. Huh, Lorentzian polynomials, https://arxiv.org/abs/1902.03719.
module Matrix.OrderedSymmetricForm where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using () renaming (+_ to ℤ+)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (0ℓ)
import Polynomial.IntegerSolver as IS
import Probability.Order
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)

record DiscreteOrderedField : Set₁ where
  infixl 6 _+_
  infixl 7 _*_
  infix 8 -_
  infix 4 _≟_
  field
    Carrier : Set
    _+_ _*_ : Carrier → Carrier → Carrier
    -_ : Carrier → Carrier
    0# 1# : Carrier
    isCommutativeRing : IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#

  commutativeRing : CommutativeRing 0ℓ 0ℓ
  commutativeRing = record
    { Carrier = Carrier ; _≈_ = _≡_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_
    ; 0# = 0# ; 1# = 1# ; isCommutativeRing = isCommutativeRing }

  field
    ordered : Probability.Order.Ordered (CommutativeRing.commutativeSemiring commutativeRing) 0ℓ

  open Probability.Order.Ordered ordered public

  field
    ≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    ≤-total : ∀ x y → x ≤ y ⊎ y ≤ x
    _≟_ : (x y : Carrier) → Dec (x ≡ y)
    1≢0 : 1# ≢ 0#
    inverse : ∀ a → a ≢ 0# → ∃ λ b → a * b ≡ 1#

module Facts (K : DiscreteOrderedField) where
  open DiscreteOrderedField K public
  open CommutativeRing commutativeRing public
    using (_-_; +-identityˡ; +-identityʳ; +-comm; +-assoc; *-comm; *-assoc; *-identityˡ; *-identityʳ;
           distribˡ; distribʳ; zeroˡ; zeroʳ; -‿inverseˡ; -‿inverseʳ)
  open IS commutativeRing public using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = ≤-reflexive refl

  _≤?_ : ∀ x y → Dec (x ≤ y)
  x ≤? y with ≤-total x y
  ... | inj₁ le = yes le
  ... | inj₂ ge with x ≟ y
  ...   | yes e = yes (≤-reflexive e)
  ...   | no ne = no λ le → ne (≤-antisym le ge)

  ----------------------------------------------------------------------
  -- Strict order.

  infix 4 _<_ _<?_ _≤?_
  _<_ : Carrier → Carrier → Set
  x < y = ¬ (y ≤ x)

  _<?_ : ∀ x y → Dec (x < y)
  x <? y with y ≤? x
  ... | yes le = no λ lt → lt le
  ... | no gt = yes gt

  <⇒≤ : ∀ {x y} → x < y → x ≤ y
  <⇒≤ {x} {y} lt with ≤-total x y
  ... | inj₁ le = le
  ... | inj₂ ge = ⊥-elim (lt ge)

  ≮⇒≥ : ∀ {x y} → ¬ x < y → y ≤ x
  ≮⇒≥ {x} {y} nlt with y ≤? x
  ... | yes le = le
  ... | no gt = ⊥-elim (nlt gt)

  <-irrefl : ∀ {x y} → x ≡ y → ¬ x < y
  <-irrefl e lt = lt (≤-reflexive (sym e))

  <-≤-trans : ∀ {x y z} → x < y → y ≤ z → x < z
  <-≤-trans lt le ge = lt (≤-trans le ge)

  ≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
  ≤-<-trans le lt ge = lt (≤-trans ge le)

  <-asym : ∀ {x y} → x < y → ¬ y < x
  <-asym lt gt = gt (<⇒≤ lt)

  <-cmp : ∀ x y → Tri (x < y) (x ≡ y) (y < x)
  <-cmp x y with x ≟ y
  ... | yes e = tri≈ (<-irrefl e) e (<-irrefl (sym e))
  ... | no ne with x ≤? y
  ...   | yes le = tri< (λ ge → ne (≤-antisym le ge)) ne (λ gt → gt le)
  ...   | no gt = tri> (λ lt → gt (<⇒≤ lt)) ne gt

  pos⇒≢0 : ∀ {x} → 0# < x → x ≢ 0#
  pos⇒≢0 h e = <-irrefl (sym e) h

  0<1 : 0# < 1#
  0<1 le = 1≢0 (≤-antisym le 0≤1)

  ----------------------------------------------------------------------
  -- Addition.

  +-monoˡ-≤ : ∀ z {x y} → x ≤ y → x + z ≤ y + z
  +-monoˡ-≤ z le = +-mono le ≤-refl

  +-monoʳ-≤ : ∀ z {x y} → x ≤ y → z + x ≤ z + y
  +-monoʳ-≤ z le = +-mono ≤-refl le

  diff-nonneg⇒≤ : ∀ {p q} → 0# ≤ q - p → p ≤ q
  diff-nonneg⇒≤ {p} {q} h = subst₂ _≤_ (+-identityˡ p)
    (solve 2 (λ p q → (q :- p) :+ p := q) refl p q) (+-monoˡ-≤ p h)

  diff-nonpos⇒≤ : ∀ {p q} → p - q ≤ 0# → p ≤ q
  diff-nonpos⇒≤ {p} {q} h = subst₂ _≤_
    (solve 2 (λ p q → (p :- q) :+ q := p) refl p q) (+-identityˡ q) (+-monoˡ-≤ q h)

  neg-antimono : ∀ {x y} → x ≤ y → - y ≤ - x
  neg-antimono {x} {y} le = subst₂ _≤_
    (solve 2 (λ x y → x :+ (:- x :+ :- y) := :- y) refl x y)
    (solve 2 (λ x y → y :+ (:- x :+ :- y) := :- x) refl x y)
    (+-monoˡ-≤ (- x + - y) le)

  neg-neg : ∀ x → - (- x) ≡ x
  neg-neg = solve 1 (λ x → :- (:- x) := x) refl

  neg-0 : - 0# ≡ 0#
  neg-0 = solve 0 (:- con (ℤ+ 0) := con (ℤ+ 0)) refl

  +-mono-<-≤ : ∀ {a b c d} → a < b → c ≤ d → a + c < b + d
  +-mono-<-≤ {a} {b} {c} {d} lt le ge = lt (subst₂ _≤_
    (solve 2 (λ b d → (b :+ d) :+ :- d := b) refl b d)
    (solve 2 (λ a d → (a :+ d) :+ :- d := a) refl a d)
    (+-monoˡ-≤ (- d) (≤-trans ge (+-monoʳ-≤ a le))))

  +-mono-≤-< : ∀ {a b c d} → a ≤ b → c < d → a + c < b + d
  +-mono-≤-< {a} {b} {c} {d} le lt = subst₂ _<_ (+-comm c a) (+-comm d b) (+-mono-<-≤ lt le)

  ----------------------------------------------------------------------
  -- Multiplication.

  *-nonneg : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a * b
  *-nonneg {a} {b} ha hb = subst (_≤ a * b) (zeroʳ a) (*-mono-nonneg ha hb)

  *-nonpos : ∀ {a b} → 0# ≤ a → b ≤ 0# → a * b ≤ 0#
  *-nonpos {a} {b} ha hb = subst (a * b ≤_) (zeroʳ a) (*-mono-nonneg ha hb)

  no-zero-divisors : ∀ a b → a * b ≡ 0# → a ≢ 0# → b ≡ 0#
  no-zero-divisors a b e a≢0 with inverse a a≢0
  ... | c , ac = trans (sym (*-identityˡ b)) (trans (cong (_* b) (sym ac))
    (trans (solve 3 (λ a c b → a :* c :* b := c :* (a :* b)) refl a c b)
      (trans (cong (c *_) e) (zeroʳ c))))

  *-pos : ∀ {a b} → 0# < a → 0# < b → 0# < a * b
  *-pos {a} {b} ha hb le = pos⇒≢0 hb
    (no-zero-divisors a b (≤-antisym le (*-nonneg (<⇒≤ ha) (<⇒≤ hb))) (pos⇒≢0 ha))

  cancel-nonpos : ∀ {a t} → 0# < a → a * t ≤ 0# → t ≤ 0#
  cancel-nonpos {a} {t} ha h = ≮⇒≥ λ ht → *-pos ha ht h

  cancel-nonneg : ∀ {a t} → 0# < a → 0# ≤ a * t → 0# ≤ t
  cancel-nonneg {a} {t} ha h = ≮⇒≥ λ ht → *-pos ha (negative ht)
    (subst₂ _≤_ (solve 2 (λ a t → :- (a :* t) := a :* :- t) refl a t) neg-0 (neg-antimono h))
    where
    negative : t < 0# → 0# < - t
    negative lt le = lt (subst₂ _≤_ neg-0 (neg-neg t) (neg-antimono le))

  square-nonneg : ∀ x → 0# ≤ x * x
  square-nonneg x with ≤-total 0# x
  ... | inj₁ h = *-nonneg h h
  ... | inj₂ h = subst (0# ≤_) (solve 1 (λ x → :- x :* :- x := x :* x) refl x) (*-nonneg h′ h′)
    where h′ = subst (_≤ - x) neg-0 (neg-antimono h)

  square-zero : ∀ x → x * x ≤ 0# → x ≡ 0#
  square-zero x h with x ≟ 0#
  ... | yes e = e
  ... | no ne = no-zero-divisors x x (≤-antisym h (square-nonneg x)) ne

  square-pos : ∀ {x} → x ≢ 0# → 0# < x * x
  square-pos ne h = ne (square-zero _ h)

------------------------------------------------------------------------
-- Forms.

module Form (K : DiscreteOrderedField) where
 open Facts K

 module On {a} {V : Set a} (_⊕_ : V → V → V) (_⊙_ : Carrier → V → V) (B : V → V → Carrier)
  (B-sym : ∀ x y → B x y ≡ B y x)
  (B-⊕ : ∀ x y z → B (x ⊕ y) z ≡ B x z + B y z)
  (B-⊙ : ∀ s x z → B (s ⊙ x) z ≡ s * B x z) where

  Q : V → Carrier
  Q x = B x x

  comb : Carrier → V → Carrier → V → V
  comb s x t y = (s ⊙ x) ⊕ (t ⊙ y)

  B-combˡ : ∀ s x t y z → B (comb s x t y) z ≡ s * B x z + t * B y z
  B-combˡ s x t y z = trans (B-⊕ _ _ z) (cong₂ _+_ (B-⊙ s x z) (B-⊙ t y z))

  B-combʳ : ∀ z s x t y → B z (comb s x t y) ≡ s * B z x + t * B z y
  B-combʳ z s x t y = trans (B-sym z _) (trans (B-combˡ s x t y z)
    (cong₂ (λ p q → s * p + t * q) (B-sym x z) (B-sym y z)))

  Q-comb : ∀ s x t y → Q (comb s x t y) ≡ s * s * Q x + (1# + 1#) * (s * t) * B x y + t * t * Q y
  Q-comb s x t y = trans (B-combˡ s x t y _)
    (trans (cong₂ (λ p q → s * p + t * q) (B-combʳ x s x t y)
             (trans (B-combʳ y s x t y) (cong (λ p → s * p + t * Q y) (B-sym y x))))
      (solve 5 (λ s t p b q → s :* (s :* p :+ t :* b) :+ t :* (s :* b :+ t :* q)
                 := s :* s :* p :+ con (ℤ+ 2) :* (s :* t) :* b :+ t :* t :* q) refl s t (Q x) (B x y) (Q y)))

  ----------------------------------------------------------------------
  -- Radical of a form that is nonnegative on the span of x and y.

  radical-test : V → V → V
  radical-test x y = comb (Q y + 1#) x (- B x y) y

  radical-neg : ∀ x y → Q x ≡ 0# → B x y ≢ 0# → 0# ≤ Q y → Q (radical-test x y) < 0#
  radical-neg x y Qx0 ne Qy≥0 h =
    ne (square-zero b (cancel-nonpos weight>0 (diff-nonpos⇒≤ (subst (_≤ 0#) (solve 1 (λ p → p := p :- con (ℤ+ 0)) refl _) bound))))
    where
    b d : Carrier
    b = B x y
    d = Q y
    weight>0 : 0# < d + (1# + 1#)
    weight>0 = <-≤-trans (subst (_< 1# + 1#) (+-identityˡ 0#) (+-mono-<-≤ 0<1 0≤1))
      (subst (_≤ d + (1# + 1#)) (+-identityˡ (1# + 1#)) (+-monoˡ-≤ (1# + 1#) Qy≥0))
    value : Q (radical-test x y) ≡ - ((d + (1# + 1#)) * (b * b))
    value = trans (Q-comb (d + 1#) x (- b) y)
      (trans (cong (λ p → (d + 1#) * (d + 1#) * p + (1# + 1#) * ((d + 1#) * - b) * b + - b * - b * d) Qx0)
        (solve 2 (λ d b → (d :+ con (ℤ+ 1)) :* (d :+ con (ℤ+ 1)) :* con (ℤ+ 0) :+ con (ℤ+ 2) :* ((d :+ con (ℤ+ 1)) :* :- b) :* b :+ :- b :* :- b :* d
                   := :- ((d :+ con (ℤ+ 2)) :* (b :* b))) refl d b))
    bound : (d + (1# + 1#)) * (b * b) ≤ 0#
    bound = subst₂ _≤_ (neg-neg _) neg-0 (neg-antimono (subst (0# ≤_) value h))

  ----------------------------------------------------------------------
  -- Cauchy–Schwarz.

  -- Q x · y − B x y · x, the component of y that is B-orthogonal to x.
  orthogonal : V → V → V
  orthogonal x y = comb (Q x) y (- B x y) x

  B-orthogonal : ∀ x y → B x (orthogonal x y) ≡ 0#
  B-orthogonal x y = trans (B-combʳ x (Q x) y (- B x y) x)
    (solve 2 (λ p b → p :* b :+ :- b :* p := con (ℤ+ 0)) refl (Q x) (B x y))

  Q-orthogonal : ∀ x y → Q (orthogonal x y) ≡ Q x * (Q x * Q y - B x y * B x y)
  Q-orthogonal x y = trans (Q-comb (Q x) y (- B x y) x)
    (trans (cong (λ p → Q x * Q x * Q y + (1# + 1#) * (Q x * - B x y) * p + - B x y * - B x y * Q x) (B-sym y x))
      (solve 3 (λ p q b → p :* p :* q :+ con (ℤ+ 2) :* (p :* :- b) :* b :+ :- b :* :- b :* p
                 := p :* (p :* q :- b :* b)) refl (Q x) (Q y) (B x y)))

  -- Q on the span of x and the orthogonal component of y.
  Q-orthogonal-comb : ∀ s t x y →
    Q (comb s x t (orthogonal x y)) ≡ s * s * Q x + t * t * Q (orthogonal x y)
  Q-orthogonal-comb s t x y = trans (Q-comb s x t (orthogonal x y))
    (trans (cong (λ b → s * s * Q x + (1# + 1#) * (s * t) * b + t * t * Q (orthogonal x y)) (B-orthogonal x y))
      (solve 3 (λ p q r → p :+ q :* con (ℤ+ 0) :+ r := p :+ r) refl _ _ _))

  module Positive (psd : ∀ v → 0# ≤ Q v) where

    psd-radical : ∀ x y → Q x ≡ 0# → B x y ≡ 0#
    psd-radical x y Qx0 with B x y ≟ 0#
    ... | yes e = e
    ... | no ne = ⊥-elim (radical-neg x y Qx0 ne (psd y) (psd (radical-test x y)))

    psd-cauchy-schwarz : ∀ x y → B x y * B x y ≤ Q x * Q y
    psd-cauchy-schwarz x y with <-cmp 0# (Q x)
    ... | tri< Qx>0 _ _ = diff-nonneg⇒≤ (cancel-nonneg Qx>0 (subst (0# ≤_) (Q-orthogonal x y) (psd (orthogonal x y))))
    ... | tri≈ _ e _ = ≤-reflexive (trans (cong (λ b → b * b) (psd-radical x y (sym e)))
                                      (trans (zeroˡ 0#) (sym (trans (cong (_* Q y) (sym e)) (zeroˡ (Q y))))))
    ... | tri> _ _ Qx<0 = ⊥-elim (Qx<0 (psd x))

  ----------------------------------------------------------------------
  -- Reverse Cauchy–Schwarz.

  module Reverse (u : V → Carrier)
    (u-⊕ : ∀ x y → u (x ⊕ y) ≡ u x + u y)
    (u-⊙ : ∀ s x → u (s ⊙ x) ≡ s * u x)
    (on-kernel : ∀ v → u v ≡ 0# → Q v ≤ 0#) where

    reverse-cauchy-schwarz : ∀ x y → 0# < Q x → Q x * Q y ≤ B x y * B x y
    reverse-cauchy-schwarz x y Qx>0 =
      diff-nonpos⇒≤ (cancel-nonpos Qx>0 (subst (_≤ 0#) (Q-orthogonal x y) Qz≤0))
      where
      z w : V
      z = orthogonal x y
      w = comb (u x) z (- u z) x
      ux≢0 : u x ≢ 0#
      ux≢0 e = Qx>0 (on-kernel x e)
      uw : u w ≡ 0#
      uw = trans (u-⊕ _ _) (trans (cong₂ _+_ (u-⊙ (u x) z) (u-⊙ (- u z) x))
             (solve 2 (λ p q → p :* q :+ :- q :* p := con (ℤ+ 0)) refl (u x) (u z)))
      Qw : Q w ≡ u x * u x * Q z + u z * u z * Q x
      Qw = trans (Q-comb (u x) z (- u z) x)
        (trans (cong (λ b → u x * u x * Q z + (1# + 1#) * (u x * - u z) * b + - u z * - u z * Q x)
                 (trans (B-sym z x) (B-orthogonal x y)))
          (solve 4 (λ p q r s → p :* p :* r :+ con (ℤ+ 2) :* (p :* :- q) :* con (ℤ+ 0) :+ :- q :* :- q :* s
                     := p :* p :* r :+ q :* q :* s) refl (u x) (u z) (Q z) (Q x)))
      step : u x * u x * Q z ≤ 0#
      step = ≤-trans
        (subst (_≤ u x * u x * Q z + u z * u z * Q x) (+-identityʳ _)
          (+-monoʳ-≤ (u x * u x * Q z) (*-nonneg (square-nonneg (u z)) (<⇒≤ Qx>0))))
        (subst (_≤ 0#) Qw (on-kernel w uw))
      Qz≤0 : Q z ≤ 0#
      Qz≤0 = cancel-nonpos (square-pos ux≢0) step

  ----------------------------------------------------------------------
  -- One positive direction, without a basis: Q is positive definite on no
  -- pair of vectors.

  PositivePlane : V → V → Set
  PositivePlane x y = ∀ s t → ¬ (s ≡ 0# × t ≡ 0#) → 0# < Q (comb s x t y)

  orthogonal-positive-plane : ∀ x y → 0# < Q x → 0# < Q (orthogonal x y) → PositivePlane x (orthogonal x y)
  orthogonal-positive-plane x y Qx>0 Qz>0 s t nonzero =
    subst (0# <_) (sym (Q-orthogonal-comb s t x y)) positive
    where
    term : ∀ c w → 0# < w → 0# ≤ c * c * w
    term c w w>0 = *-nonneg (square-nonneg c) (<⇒≤ w>0)
    sum>0 : ∀ p q → 0# < p → 0# ≤ q → 0# < p + q
    sum>0 p q hp hq = subst (_< p + q) (+-identityˡ 0#) (+-mono-<-≤ hp hq)
    positive : 0# < s * s * Q x + t * t * Q (orthogonal x y)
    positive with s ≟ 0#
    ... | no s≢0 = sum>0 _ _ (*-pos (square-pos s≢0) Qx>0) (term t _ Qz>0)
    ... | yes s≡0 = subst (0# <_) (+-comm _ _)
      (sum>0 _ _ (*-pos (square-pos (λ t≡0 → nonzero (s≡0 , t≡0))) Qz>0) (term s _ Qx>0))

  no-positive-plane-reverse : (∀ x y → ¬ PositivePlane x y) →
    ∀ x y → 0# < Q x → Q x * Q y ≤ B x y * B x y
  no-positive-plane-reverse none x y Qx>0 =
    diff-nonpos⇒≤ (cancel-nonpos Qx>0 (subst (_≤ 0#) (Q-orthogonal x y)
      (≮⇒≥ λ Qz>0 → none x (orthogonal x y) (orthogonal-positive-plane x y Qx>0 Qz>0))))
