{-# OPTIONS --safe --without-K #-}
-- Divisors: finitely supported integer functions on a type A of points with decidable equality, as the free abelian
-- group on A.
--
-- A divisor is a finite list of terms (P, n); `coeff D P` is the sum of the n listed at P, and D ≈ E when D and E
-- have the same coefficients.  Terms may repeat and cancel, so no quotient type or normal form is needed.
--
-- Results.
--   `isAbelianGroup`   (Divisor, ≈, ++, [], negate) is an abelian group; `coeff P` is a homomorphism to ℤ.
--   `pair w`           the homomorphism D ↦ Σ_P D(P)·w(P) for a weight w : A → ℤ; it respects ≈ (`pair-cong`)
--                      and is the only such map with h (n·P) = n·w(P) (`pair-unique`).
--   `degree`           pair with weight 1.  Weights w(P) = [k(P) : k] give the degree over a non-closed field k.
--   `≤-isPartialOrder` the coefficientwise order; `Effective D` is 0 ≤ D; `pair-mono` for weights w ≥ 0.
--
-- References: H. Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., GTM 254, Definition 1.4.1;
-- W. Fulton, Algebraic Curves, §8.1, http://www.math.lsa.umich.edu/~wfulton/CurveBook.pdf.
open import Relation.Binary.Definitions using (DecidableEquality)

module Algebra.Divisor {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; -_; _+_; _-_; _*_; _≤_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length)
open import Data.List.Properties using (filter-notAll; length-filter)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat.Base as ℕ using (ℕ; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (yes; no; ¬?)
open import Relation.Binary.PropositionalEquality
open import Algebra.Structures using (IsAbelianGroup)
open import Relation.Binary.Structures using (IsEquivalence; IsPartialOrder)

Divisor : Set a
Divisor = List (A × ℤ)

-- n·P.
single : A → ℤ → Divisor
single P n = (P , n) ∷ []

-- The value of the term (Q , n) at P.
at : A → ℤ → A → ℤ
at Q n P with P ≟ Q
... | yes _ = n
... | no _ = 0ℤ

at-same : ∀ P n → at P n P ≡ n
at-same P n with P ≟ P
... | yes _ = refl
... | no P≢P = ⊥-elim (P≢P refl)

at-other : ∀ {P Q} n → P ≢ Q → at Q n P ≡ 0ℤ
at-other {P} {Q} n P≢Q with P ≟ Q
... | yes P≡Q = ⊥-elim (P≢Q P≡Q)
... | no _ = refl

coeff : Divisor → A → ℤ
coeff [] P = 0ℤ
coeff ((Q , n) ∷ D) P = at Q n P + coeff D P

coeff-skip : ∀ {P Q} n D → P ≢ Q → coeff ((Q , n) ∷ D) P ≡ coeff D P
coeff-skip {P} n D P≢Q = trans (cong (_+ coeff D P) (at-other n P≢Q)) (ℤP.+-identityˡ (coeff D P))

coeff-single : ∀ P n Q → coeff (single P n) Q ≡ at P n Q
coeff-single P n Q = ℤP.+-identityʳ _

infix 4 _≈_
_≈_ : Divisor → Divisor → Set a
D ≈ E = ∀ P → coeff D P ≡ coeff E P

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence = record
  { refl = λ _ → refl ; sym = λ e P → sym (e P) ; trans = λ e f P → trans (e P) (f P) }

negate : Divisor → Divisor
negate = map (λ t → proj₁ t , - proj₂ t)

------------------------------------------------------------------------
-- The group.

coeff-++ : ∀ D E P → coeff (D ++ E) P ≡ coeff D P + coeff E P
coeff-++ [] E P = sym (ℤP.+-identityˡ _)
coeff-++ ((Q , n) ∷ D) E P =
  trans (cong (_+_ (at Q n P)) (coeff-++ D E P)) (sym (ℤP.+-assoc (at Q n P) _ _))

private
  at-neg : ∀ Q n P → at Q (- n) P ≡ - at Q n P
  at-neg Q n P with P ≟ Q
  ... | yes _ = refl
  ... | no _ = refl

coeff-negate : ∀ D P → coeff (negate D) P ≡ - coeff D P
coeff-negate [] P = refl
coeff-negate ((Q , n) ∷ D) P =
  trans (cong₂ _+_ (at-neg Q n P) (coeff-negate D P)) (sym (ℤP.neg-distrib-+ (at Q n P) _))

++-cong : ∀ {D D′ E E′} → D ≈ D′ → E ≈ E′ → D ++ E ≈ D′ ++ E′
++-cong {D} {D′} {E} {E′} d e P =
  trans (coeff-++ D E P) (trans (cong₂ _+_ (d P) (e P)) (sym (coeff-++ D′ E′ P)))

negate-cong : ∀ {D E} → D ≈ E → negate D ≈ negate E
negate-cong {D} {E} e P = trans (coeff-negate D P) (trans (cong -_ (e P)) (sym (coeff-negate E P)))

private
  ++-comm : ∀ D E → D ++ E ≈ E ++ D
  ++-comm D E P = trans (coeff-++ D E P) (trans (ℤP.+-comm (coeff D P) _) (sym (coeff-++ E D P)))

  ++-inverseˡ : ∀ D → negate D ++ D ≈ []
  ++-inverseˡ D P = trans (coeff-++ (negate D) D P)
    (trans (cong (_+ coeff D P) (coeff-negate D P)) (ℤP.+-inverseˡ (coeff D P)))

isAbelianGroup : IsAbelianGroup _≈_ _++_ [] negate
isAbelianGroup = record
  { isGroup = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = ≈-isEquivalence ; ∙-cong = λ {D} {D′} {E} {E′} → ++-cong {D} {D′} {E} {E′} }
        ; assoc = λ D E F P → cong (λ G → coeff G P) (Data.List.Properties.++-assoc D E F)
        }
      ; identity = (λ D P → refl) , (λ D P → cong (λ G → coeff G P) (Data.List.Properties.++-identityʳ D))
      }
    ; inverse = ++-inverseˡ , (λ D P → trans (++-comm D (negate D) P) (++-inverseˡ D P))
    ; ⁻¹-cong = λ {D} {E} → negate-cong {D} {E}
    }
  ; comm = ++-comm
  }

------------------------------------------------------------------------
-- The pairing with a weight on the points.

pair : (A → ℤ) → Divisor → ℤ
pair w [] = 0ℤ
pair w ((P , n) ∷ D) = n * w P + pair w D

pair-single : ∀ w P n → pair w (single P n) ≡ n * w P
pair-single w P n = ℤP.+-identityʳ _

pair-++ : ∀ w D E → pair w (D ++ E) ≡ pair w D + pair w E
pair-++ w [] E = sym (ℤP.+-identityˡ _)
pair-++ w ((P , n) ∷ D) E =
  trans (cong (_+_ (n * w P)) (pair-++ w D E)) (sym (ℤP.+-assoc (n * w P) _ _))

pair-negate : ∀ w D → pair w (negate D) ≡ - pair w D
pair-negate w [] = refl
pair-negate w ((P , n) ∷ D) = trans
  (cong₂ _+_ (sym (ℤP.neg-distribˡ-* n (w P))) (pair-negate w D))
  (sym (ℤP.neg-distrib-+ (n * w P) _))

pair-weight : ∀ {w w′} → (∀ P → w P ≡ w′ P) → ∀ D → pair w D ≡ pair w′ D
pair-weight e [] = refl
pair-weight e ((P , n) ∷ D) = cong₂ _+_ (cong (n *_) (e P)) (pair-weight e D)

private
  -- All terms of D away from the point P.
  remove : A → Divisor → Divisor
  remove P = filter (λ t → ¬? (proj₁ t ≟ P))

  coeff-remove-same : ∀ P D → coeff (remove P D) P ≡ 0ℤ
  coeff-remove-same P [] = refl
  coeff-remove-same P ((Q , n) ∷ D) with Q ≟ P
  ... | yes _ = coeff-remove-same P D
  ... | no Q≢P = cong₂ _+_ (at-other n (Q≢P ∘ sym)) (coeff-remove-same P D)

  coeff-remove-other : ∀ {P R} → R ≢ P → ∀ D → coeff (remove P D) R ≡ coeff D R
  coeff-remove-other R≢P [] = refl
  coeff-remove-other {P} {R} R≢P ((Q , n) ∷ D) with Q ≟ P
  ... | yes refl = trans (coeff-remove-other R≢P D)
          (sym (coeff-skip n D R≢P))
  ... | no _ = cong (_+_ (at Q n R)) (coeff-remove-other R≢P D)

  -- Collecting the terms at P.
  split : ∀ w P D → pair w D ≡ coeff D P * w P + pair w (remove P D)
  split w P [] = sym (trans (ℤP.+-identityʳ _) (ℤP.*-zeroˡ (w P)))
  split w P ((Q , n) ∷ D) with Q ≟ P
  ... | yes refl = trans (cong (_+_ (n * w P)) (split w P D))
          (trans (solve 4 (λ n c x r → n :* x :+ (c :* x :+ r) := (n :+ c) :* x :+ r) refl
                    n (coeff D P) (w P) (pair w (remove P D)))
                 (cong (λ m → (m + coeff D P) * w P + pair w (remove P D)) (sym (at-same P n))))
    where open +-*-Solver
  ... | no Q≢P = trans (cong (_+_ (n * w Q)) (split w P D))
          (trans (solve 3 (λ x y z → x :+ (y :+ z) := y :+ (x :+ z)) refl
                    (n * w Q) (coeff D P * w P) (pair w (remove P D)))
                 (cong (λ (m : ℤ) → m * w P + (n * w Q + pair w (remove P D)))
                    (sym (coeff-skip {P} {Q} n D (λ (e : P ≡ Q) → Q≢P (sym e))))))
    where open +-*-Solver

  shorter : ∀ P n D → length (remove P ((P , n) ∷ D)) ℕ.≤ length D
  shorter P n D with P ≟ P
  ... | yes _ = length-filter (λ t → ¬? (proj₁ t ≟ P)) D
  ... | no P≢P = ⊥-elim (P≢P refl)

-- If every term D(P)·w(P) lies in a submonoid S of ℤ, so does pair w D.
module _ {s} (S : ℤ → Set s) (S0 : S 0ℤ) (S+ : ∀ {x y} → S x → S y → S (x + y)) (w : A → ℤ) where

  private
    collect : ∀ k D → length D ℕ.≤ k → (∀ P → S (coeff D P * w P)) → S (pair w D)
    collect k [] _ _ = S0
    collect (suc k) D@((P , n) ∷ D′) (s≤s l) h =
      subst S (sym (split w P D)) (S+ (h P) (collect k (remove P D) (ℕP.≤-trans (shorter P n D′) l) h′))
      where
      h′ : ∀ Q → S (coeff (remove P D) Q * w Q)
      h′ Q with Q ≟ P
      ... | yes refl = subst S (sym (trans (cong (_* w P) (coeff-remove-same P D)) (ℤP.*-zeroˡ (w P)))) S0
      ... | no Q≢P = subst (λ c → S (c * w Q)) (sym (coeff-remove-other Q≢P D)) (h Q)

  pair-closed : ∀ D → (∀ P → S (coeff D P * w P)) → S (pair w D)
  pair-closed D = collect (length D) D ℕP.≤-refl

pair-zero : ∀ w D → D ≈ [] → pair w D ≡ 0ℤ
pair-zero w D z = pair-closed (_≡ 0ℤ) refl (λ p q → cong₂ _+_ p q) w D
  (λ P → trans (cong (_* w P) (z P)) (ℤP.*-zeroˡ (w P)))

pair-cong : ∀ w {D E} → D ≈ E → pair w D ≡ pair w E
pair-cong w {D} {E} e = ℤP.i-j≡0⇒i≡j (pair w D) (pair w E) (trans
  (sym (trans (pair-++ w D (negate E)) (cong (_+_ (pair w D)) (pair-negate w E))))
  (pair-zero w (D ++ negate E) λ P → trans (coeff-++ D (negate E) P)
    (trans (cong₂ _+_ (e P) (coeff-negate E P)) (ℤP.+-inverseʳ (coeff E P)))))

-- Universal property: a map that respects ≈ and addition is determined by its values on n·P.
pair-unique : ∀ w (h : Divisor → ℤ) → (∀ {D E} → D ≈ E → h D ≡ h E) → (∀ D E → h (D ++ E) ≡ h D + h E) →
  (∀ P n → h (single P n) ≡ n * w P) → ∀ D → h D ≡ pair w D
pair-unique w h h-cong h-++ h-single [] =
  identityˡ-unique (h []) (h []) (sym (h-++ [] []))
  where open import Algebra.Properties.AbelianGroup ℤP.+-0-abelianGroup using (identityˡ-unique)
pair-unique w h h-cong h-++ h-single ((P , n) ∷ D) =
  trans (h-++ (single P n) D) (cong₂ _+_ (h-single P n) (pair-unique w h h-cong h-++ h-single D))

------------------------------------------------------------------------
-- Degree.

degree : Divisor → ℤ
degree = pair (λ _ → 1ℤ)

degree-single : ∀ P n → degree (single P n) ≡ n
degree-single P n = trans (pair-single (λ _ → 1ℤ) P n) (ℤP.*-identityʳ n)

------------------------------------------------------------------------
-- The coefficientwise order.

infix 4 _≤ᴰ_
_≤ᴰ_ : Divisor → Divisor → Set a
D ≤ᴰ E = ∀ P → coeff D P ≤ coeff E P

Effective : Divisor → Set a
Effective D = [] ≤ᴰ D

≤-isPartialOrder : IsPartialOrder _≈_ _≤ᴰ_
≤-isPartialOrder = record
  { isPreorder = record
    { isEquivalence = ≈-isEquivalence
    ; reflexive = λ e P → ℤP.≤-reflexive (e P)
    ; trans = λ p q P → ℤP.≤-trans (p P) (q P)
    }
  ; antisym = λ p q P → ℤP.≤-antisym (p P) (q P)
  }

++-mono : ∀ {D D′ E E′} → D ≤ᴰ D′ → E ≤ᴰ E′ → D ++ E ≤ᴰ D′ ++ E′
++-mono {D} {D′} {E} {E′} p q P =
  subst₂ _≤_ (sym (coeff-++ D E P)) (sym (coeff-++ D′ E′ P)) (ℤP.+-mono-≤ (p P) (q P))

effective-++ : ∀ {D E} → Effective D → Effective E → Effective (D ++ E)
effective-++ {D} {E} = ++-mono {[]} {D} {[]} {E}

private
  coeff-diff : ∀ D E P → coeff (E ++ negate D) P ≡ coeff E P - coeff D P
  coeff-diff D E P = trans (coeff-++ E (negate D) P) (cong (_+_ (coeff E P)) (coeff-negate D P))

≤⇒effective : ∀ {D E} → D ≤ᴰ E → Effective (E ++ negate D)
≤⇒effective {D} {E} p P = subst (0ℤ ≤_) (sym (coeff-diff D E P)) (ℤP.i≤j⇒0≤j-i (p P))

effective⇒≤ : ∀ {D E} → Effective (E ++ negate D) → D ≤ᴰ E
effective⇒≤ {D} {E} p P = ℤP.0≤i-j⇒j≤i (subst (0ℤ ≤_) (coeff-diff D E P) (p P))

private
  *-nonneg : ∀ {x y} → 0ℤ ≤ x → 0ℤ ≤ y → 0ℤ ≤ x * y
  *-nonneg {+ m} {+ n} _ _ = subst (0ℤ ≤_) (ℤP.pos-* m n) (ℤ.+≤+ ℕ.z≤n)

pair-nonneg : ∀ {w} → (∀ P → 0ℤ ≤ w P) → ∀ D → Effective D → 0ℤ ≤ pair w D
pair-nonneg {w} w≥0 D eff =
  pair-closed (0ℤ ≤_) ℤP.≤-refl ℤP.+-mono-≤ w D (λ P → *-nonneg (eff P) (w≥0 P))

pair-mono : ∀ {w} → (∀ P → 0ℤ ≤ w P) → ∀ {D E} → D ≤ᴰ E → pair w D ≤ pair w E
pair-mono {w} w≥0 {D} {E} p = ℤP.0≤i-j⇒j≤i (subst (0ℤ ≤_)
  (trans (pair-++ w E (negate D)) (cong (_+_ (pair w E)) (pair-negate w D)))
  (pair-nonneg w≥0 (E ++ negate D) (≤⇒effective {D} {E} p)))

degree-mono : ∀ {D E} → D ≤ᴰ E → degree D ≤ degree E
degree-mono {D} {E} = pair-mono (λ _ → ℤ.+≤+ ℕ.z≤n) {D} {E}
