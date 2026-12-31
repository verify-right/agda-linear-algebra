{-# OPTIONS --safe --without-K #-}
-- The local ring K[t]_(t) of rational functions regular at t = 0.
--
-- An element is a fraction a/b of polynomials with b(0) ≠ 0 (`Loc`, `frac`);
-- a/b ≈ c/d when a·d = c·b. The fractions form a commutative ring
-- (`localRing`) and K[t] embeds in it (`embed`, additive and
-- multiplicative up to ≈). A fraction a/b is a unit exactly when a(0) ≠ 0
-- (`unit`, `unit-regular`), so K[t]_(t) is local with maximal ideal (t).
-- With t = 1/x this is the valuation ring R∞ = {f ∈ K(x) : deg f ≤ 0} of
-- the place at infinity of K(x): a/b in t corresponds to a(1/x)/b(1/x).
--
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Ch. II, §4 (local rings); H. Stichtenoth, Algebraic Function Fields and
--   Codes, 2nd ed., GTM 254, Springer, 2009, §1.2 (places of K(x)).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.LocalAtZero {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ using (Zero; module Domain)
import LinearAlgebra.FieldIntegral
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (Σ to Σ′)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality as P using (refl; cong)
open import Relation.Nullary using (¬_)

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  integral = LinearAlgebra.FieldIntegral.integral isField inverse
  open Domain integral using (cancel)
  open import Ring.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_; :-_; con)

-- The constant coefficient of a product.
coeff0-* : ∀ p q → coeff (p *ₚ q) 0 ≡ coeff p 0 * coeff q 0
coeff0-* [] q = P.sym (F.zeroˡ _)
coeff0-* (a ∷ p) q = P.trans (coeff-*-cons a p q 0) (F.+-identityʳ _)

Regular : Poly → Set
Regular b = coeff b 0 ≢ 0#

regular-* : ∀ {b d} → Regular b → Regular d → Regular (b *ₚ d)
regular-* {b} {d} rb rd z = integral rb rd (P.trans (P.sym (coeff0-* b d)) z)

regular-nonzero : ∀ {b} → Regular b → ¬ Zero b
regular-nonzero rb z = rb (at z 0)

record Loc : Set where
  constructor frac
  field
    num den : Poly
    regular : Regular den
open Loc public

infix 4 _≈ᴸ_
_≈ᴸ_ : Loc → Loc → Set
x ≈ᴸ y = num x *ₚ den y ≈ₚ num y *ₚ den x

------------------------------------------------------------------------
-- Operations.

infixl 6 _+ᴸ_
infixl 7 _*ᴸ_

_+ᴸ_ _*ᴸ_ : Loc → Loc → Loc
x +ᴸ y = frac (num x *ₚ den y +ₚ num y *ₚ den x) (den x *ₚ den y) (regular-* {den x} {den y} (regular x) (regular y))
x *ᴸ y = frac (num x *ₚ num y) (den x *ₚ den y) (regular-* {den x} {den y} (regular x) (regular y))

-ᴸ_ : Loc → Loc
-ᴸ x = frac (-ₚ num x) (den x) (regular x)

embed : Poly → Loc
embed p = frac p (const 1#) 1≢0

0ᴸ 1ᴸ : Loc
0ᴸ = embed []
1ᴸ = embed (const 1#)

------------------------------------------------------------------------
-- Equivalence.

open import Relation.Binary.Reasoning.Setoid PR.setoid

≈ᴸ-refl : ∀ {x} → x ≈ᴸ x
≈ᴸ-refl = ≈-refl

≈ᴸ-sym : ∀ {x y} → x ≈ᴸ y → y ≈ᴸ x
≈ᴸ-sym = ≈-sym

≈ᴸ-trans : ∀ {x y z} → x ≈ᴸ y → y ≈ᴸ z → x ≈ᴸ z
≈ᴸ-trans {frac a b _} {frac c d rd} {frac e f _} p q = cancel d (regular-nonzero rd) (begin
  d *ₚ (a *ₚ f)  ≈⟨ solve 3 (λ a d f → d :* (a :* f) := (a :* d) :* f) PR.refl a d f ⟩
  (a *ₚ d) *ₚ f  ≈⟨ *-congˡ f p ⟩
  (c *ₚ b) *ₚ f  ≈⟨ solve 3 (λ b c f → (c :* b) :* f := (c :* f) :* b) PR.refl b c f ⟩
  (c *ₚ f) *ₚ b  ≈⟨ *-congˡ b q ⟩
  (e *ₚ d) *ₚ b  ≈⟨ solve 3 (λ b d e → (e :* d) :* b := d :* (e :* b)) PR.refl b d e ⟩
  d *ₚ (e *ₚ b)  ∎)

------------------------------------------------------------------------
-- Congruence.

+ᴸ-cong : ∀ {x x′ y y′} → x ≈ᴸ x′ → y ≈ᴸ y′ → x +ᴸ y ≈ᴸ x′ +ᴸ y′
+ᴸ-cong {frac a b _} {frac a′ b′ _} {frac c d _} {frac c′ d′ _} p q = begin
  (a *ₚ d +ₚ c *ₚ b) *ₚ (b′ *ₚ d′)
    ≈⟨ solve 6 (λ a b c d b′ d′ → (a :* d :+ c :* b) :* (b′ :* d′) := (a :* b′) :* (d :* d′) :+ (c :* d′) :* (b :* b′)) PR.refl a b c d b′ d′ ⟩
  (a *ₚ b′) *ₚ (d *ₚ d′) +ₚ (c *ₚ d′) *ₚ (b *ₚ b′)
    ≈⟨ +-cong (*-congˡ _ p) (*-congˡ _ q) ⟩
  (a′ *ₚ b) *ₚ (d *ₚ d′) +ₚ (c′ *ₚ d) *ₚ (b *ₚ b′)
    ≈⟨ solve 6 (λ a′ b c′ d b′ d′ → (a′ :* b) :* (d :* d′) :+ (c′ :* d) :* (b :* b′) := (a′ :* d′ :+ c′ :* b′) :* (b :* d)) PR.refl a′ b c′ d b′ d′ ⟩
  (a′ *ₚ d′ +ₚ c′ *ₚ b′) *ₚ (b *ₚ d) ∎

*ᴸ-cong : ∀ {x x′ y y′} → x ≈ᴸ x′ → y ≈ᴸ y′ → x *ᴸ y ≈ᴸ x′ *ᴸ y′
*ᴸ-cong {frac a b _} {frac a′ b′ _} {frac c d _} {frac c′ d′ _} p q = begin
  (a *ₚ c) *ₚ (b′ *ₚ d′)  ≈⟨ solve 4 (λ a c b′ d′ → (a :* c) :* (b′ :* d′) := (a :* b′) :* (c :* d′)) PR.refl a c b′ d′ ⟩
  (a *ₚ b′) *ₚ (c *ₚ d′)  ≈⟨ *-cong p q ⟩
  (a′ *ₚ b) *ₚ (c′ *ₚ d)  ≈⟨ solve 4 (λ a′ b c′ d → (a′ :* b) :* (c′ :* d) := (a′ :* c′) :* (b :* d)) PR.refl a′ b c′ d ⟩
  (a′ *ₚ c′) *ₚ (b *ₚ d)  ∎

-ᴸ-cong : ∀ {x x′} → x ≈ᴸ x′ → -ᴸ x ≈ᴸ -ᴸ x′
-ᴸ-cong {frac a b _} {frac a′ b′ _} p = begin
  (-ₚ a) *ₚ b′    ≈⟨ solve 2 (λ a b′ → (:- a) :* b′ := :- (a :* b′)) PR.refl a b′ ⟩
  -ₚ (a *ₚ b′)    ≈⟨ neg-cong p ⟩
  -ₚ (a′ *ₚ b)    ≈⟨ solve 2 (λ a′ b → :- (a′ :* b) := (:- a′) :* b) PR.refl a′ b ⟩
  (-ₚ a′) *ₚ b    ∎

------------------------------------------------------------------------
-- The commutative ring.

localRing : CommutativeRing _ _
localRing = record
  { Carrier = Loc ; _≈_ = _≈ᴸ_ ; _+_ = _+ᴸ_ ; _*_ = _*ᴸ_ ; -_ = -ᴸ_ ; 0# = 0ᴸ ; 1# = 1ᴸ
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = λ {x} → ≈ᴸ-refl {x} ; sym = λ {x} {y} → ≈ᴸ-sym {x} {y} ; trans = λ {x} {y} {z} → ≈ᴸ-trans {x} {y} {z} }
                ; ∙-cong = λ {x} {x′} {y} {y′} → +ᴸ-cong {x} {x′} {y} {y′} }
              ; assoc = λ { (frac a b _) (frac c d _) (frac e f _) →
                  solve 6 (λ a b c d e f → ((a :* d :+ c :* b) :* f :+ e :* (b :* d)) :* (b :* (d :* f))
                    := (a :* (d :* f) :+ (c :* f :+ e :* d) :* b) :* ((b :* d) :* f)) PR.refl a b c d e f } }
            ; identity = (λ { (frac a b _) → solve 2 (λ a b → (con (+ 0) :* b :+ a :* con (+ 1)) :* b := a :* (con (+ 1) :* b)) PR.refl a b })
                       , (λ { (frac a b _) → solve 2 (λ a b → (a :* con (+ 1) :+ con (+ 0) :* b) :* b := a :* (b :* con (+ 1))) PR.refl a b }) }
          ; inverse = (λ { (frac a b _) → solve 2 (λ a b → ((:- a) :* b :+ a :* b) :* con (+ 1) := con (+ 0) :* (b :* b)) PR.refl a b })
                    , (λ { (frac a b _) → solve 2 (λ a b → (a :* b :+ (:- a) :* b) :* con (+ 1) := con (+ 0) :* (b :* b)) PR.refl a b })
          ; ⁻¹-cong = λ {x} {x′} → -ᴸ-cong {x} {x′} }
        ; comm = λ { (frac a b _) (frac c d _) → solve 4 (λ a b c d → (a :* d :+ c :* b) :* (d :* b) := (c :* b :+ a :* d) :* (b :* d)) PR.refl a b c d } }
      ; *-cong = λ {x} {x′} {y} {y′} → *ᴸ-cong {x} {x′} {y} {y′}
      ; *-assoc = λ { (frac a b _) (frac c d _) (frac e f _) →
          solve 6 (λ a b c d e f → ((a :* c) :* e) :* (b :* (d :* f)) := (a :* (c :* e)) :* ((b :* d) :* f)) PR.refl a b c d e f }
      ; *-identity = (λ { (frac a b _) → solve 2 (λ a b → (con (+ 1) :* a) :* b := a :* (con (+ 1) :* b)) PR.refl a b })
                   , (λ { (frac a b _) → solve 2 (λ a b → (a :* con (+ 1)) :* b := a :* (b :* con (+ 1))) PR.refl a b })
      ; distrib = (λ { (frac a b _) (frac c d _) (frac e f _) →
          solve 6 (λ a b c d e f → (a :* (c :* f :+ e :* d)) :* ((b :* d) :* (b :* f))
            := ((a :* c) :* (b :* f) :+ (a :* e) :* (b :* d)) :* (b :* (d :* f))) PR.refl a b c d e f })
                , (λ { (frac a b _) (frac c d _) (frac e f _) →
          solve 6 (λ a b c d e f → ((c :* f :+ e :* d) :* a) :* ((d :* b) :* (f :* b))
            := ((c :* a) :* (f :* b) :+ (e :* a) :* (d :* b)) :* ((d :* f) :* b)) PR.refl a b c d e f }) }
    ; *-comm = λ { (frac a b _) (frac c d _) → solve 4 (λ a b c d → (a :* c) :* (d :* b) := (c :* a) :* (b :* d)) PR.refl a b c d } } }

------------------------------------------------------------------------
-- The embedding of K[t].

embed-cong : ∀ {p q} → p ≈ₚ q → embed p ≈ᴸ embed q
embed-cong e = *-cong e ≈-refl

embed-+ : ∀ p q → embed (p +ₚ q) ≈ᴸ embed p +ᴸ embed q
embed-+ p q = solve 2 (λ p q → (p :+ q) :* (con (+ 1) :* con (+ 1)) := (p :* con (+ 1) :+ q :* con (+ 1)) :* con (+ 1)) PR.refl p q

embed-* : ∀ p q → embed (p *ₚ q) ≈ᴸ embed p *ᴸ embed q
embed-* p q = solve 2 (λ p q → (p :* q) :* (con (+ 1) :* con (+ 1)) := (p :* q) :* con (+ 1)) PR.refl p q

------------------------------------------------------------------------
-- Units: a/b is invertible exactly when a(0) ≠ 0.

unit : ∀ x → Regular (num x) → Σ′ Loc λ y → x *ᴸ y ≈ᴸ 1ᴸ
unit (frac a b rb) ra = (frac b a ra) , solve 2 (λ a b → (a :* b) :* con (+ 1) := con (+ 1) :* (b :* a)) PR.refl a b

unit-regular : ∀ x y → x *ᴸ y ≈ᴸ 1ᴸ → Regular (num x)
unit-regular (frac a b rb) (frac c d rd) e z = regular-* {b} {d} rb rd
  (P.trans (P.sym (at (*-identityˡ (b *ₚ d)) 0)) (P.trans (P.sym (at e 0)) top))
  where
  top : coeff ((a *ₚ c) *ₚ const 1#) 0 ≡ 0#
  top = P.trans (coeff0-* (a *ₚ c) (const 1#)) (P.trans (cong (_* 1#)
    (P.trans (coeff0-* a c) (P.trans (cong (_* coeff c 0) z) (F.zeroˡ _)))) (F.zeroˡ _))
