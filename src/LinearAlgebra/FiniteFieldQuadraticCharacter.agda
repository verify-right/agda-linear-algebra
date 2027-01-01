{-# OPTIONS --safe --without-K #-}
-- The quadratic character of a finite field of odd cardinality 2h + 1.
--
-- Let U be the list of nonzero elements (`UnitList`), with |U| = h + h, h > 0, in a field where
-- −1 ≠ 1 (odd characteristic).
--
-- * Euler criterion (`euler`). For a ≠ 0, a^h ≡ 1 iff a is a square, and otherwise a^h ≡ −1.
--   Proof: a generator g of the cyclic group U has g^h = −1 (`gen-half`), since (g^h)² = 1 and
--   g^h ≠ 1 by minimality of the order.  Write a = g^k; then a^h = (−1)^k = 1 iff k is even iff
--   a = (g^(k/2))².
-- * The character χ : A → ℤ, χ 0 = 0, χ a = +1 on nonzero squares and −1 on nonsquares
--   (`χ`); it is multiplicative (`χ-mul`), and a nonsquare exists (`nonsquare`).
-- * Fibres of squaring (`fibre`). #{y ∈ {0} ∪ U : y² = a} = 1 + χ a.
--
-- References: K. Ireland and M. Rosen, A Classical Introduction to Modern Number Theory, 2nd ed.,
--   Chapter 5 (Euler's criterion and the quadratic character; section numbers not checked);
--   S. Kopparty, The Weil bounds, §4 (the use of χ in the character-sum approach).
--   The proof through a generator is in-house; Euler's criterion is classical.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)

module LinearAlgebra.FiniteFieldQuadraticCharacter {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; _∷_; []; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)

open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-identityˡ; *-identityʳ; *-comm; zeroˡ; zeroʳ; +-identityʳ; commutativeSemiring)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring
  using (_^_; ^-homo-*; ^-distrib-*; ^-assocʳ)
open import Ring.IntegerSolver (record { isCommutativeRing = isField }) using (solve; _:=_; _:+_; _:*_; :-_; con)

open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial using (UnitList; domain; fermat; nz)
open import LinearAlgebra.FiniteFieldOrder isField _≟_ inverse nontrivial using (Ord)
open import LinearAlgebra.FiniteFieldCyclic isField _≟_ inverse nontrivial using (exists-order; cover)
open import LinearAlgebra.FieldIntegral isField inverse using (integral)
open import LinearAlgebra.UniqueListCount using (count; count-zero; count-one; count-two)

------------------------------------------------------------------------
-- Generic identities.

cancel-sub : ∀ {x y} → x ⊕ (⊖ y) ≡ 𝟘 → x ≡ y
cancel-sub {x} {y} e = trans (solve 2 (λ x y → x := (x :+ :- y) :+ y) refl x y)
  (trans (cong (_⊕ y) e) (solve 1 (λ y → con (+ 0) :+ y := y) refl y))

cancel-add : ∀ {x y} → x ⊕ y ≡ 𝟘 → x ≡ (⊖ y)
cancel-add {x} {y} e = trans (solve 2 (λ x y → x := (x :+ y) :+ :- y) refl x y)
  (trans (cong (_⊕ (⊖ y)) e) (solve 1 (λ y → con (+ 0) :+ :- y := :- y) refl y))

-- x² = 1 has only the roots ±1.
sq1 : ∀ {x} → x ⊗ x ≡ 𝟙 → (x ≡ 𝟙) ⊎ (x ≡ (⊖ 𝟙))
sq1 {x} x2 with domain (x ⊕ (⊖ 𝟙)) (x ⊕ 𝟙) fact
  where
  fact : (x ⊕ (⊖ 𝟙)) ⊗ (x ⊕ 𝟙) ≡ 𝟘
  fact = trans (solve 1 (λ x → (x :+ :- con (+ 1)) :* (x :+ con (+ 1)) := x :* x :+ :- con (+ 1)) refl x)
               (trans (cong (_⊕ (⊖ 𝟙)) x2) (solve 0 (con (+ 1) :+ :- con (+ 1) := con (+ 0)) refl))
... | inj₁ e = inj₁ (cancel-sub e)
... | inj₂ e = inj₂ (cancel-add e)

ε² : (⊖ 𝟙) ⊗ (⊖ 𝟙) ≡ 𝟙
ε² = solve 0 (:- con (+ 1) :* :- con (+ 1) := con (+ 1)) refl

-- (−1)^j is ±1, and (−1)^(j+j) = 1.
ε-pow : ∀ j → (((⊖ 𝟙)) ^ j ≡ 𝟙) ⊎ (((⊖ 𝟙)) ^ j ≡ (⊖ 𝟙))
ε-pow zero = inj₁ refl
ε-pow (suc j) with ε-pow j
... | inj₁ e = inj₂ (trans (cong ((⊖ 𝟙) ⊗_) e) (*-identityʳ ((⊖ 𝟙))))
... | inj₂ e = inj₁ (trans (cong ((⊖ 𝟙) ⊗_) e) ε²)

ε-even : ∀ j → ((⊖ 𝟙)) ^ (j + j) ≡ 𝟙
ε-even j with ε-pow j
... | inj₁ e = trans (^-homo-* ((⊖ 𝟙)) j j) (trans (cong₂ _⊗_ e e) (*-identityˡ 𝟙))
... | inj₂ e = trans (^-homo-* ((⊖ 𝟙)) j j) (trans (cong₂ _⊗_ e e) ε²)

ε-odd : ∀ j → ((⊖ 𝟙)) ^ suc (j + j) ≡ (⊖ 𝟙)
ε-odd j = trans (cong ((⊖ 𝟙) ⊗_) (ε-even j)) (*-identityʳ ((⊖ 𝟙)))

parity : ∀ k → (Σ ℕ λ j → k ≡ j + j) ⊎ (Σ ℕ λ j → k ≡ suc (j + j))
parity zero = inj₁ (0 , refl)
parity (suc k) with parity k
... | inj₁ (j , e) = inj₂ (j , cong suc e)
... | inj₂ (j , e) = inj₁ (suc j , trans (cong suc e) (cong suc (sym (ℕP.+-suc j j))))

------------------------------------------------------------------------
-- Euler's criterion.

module _ {U : List A} (units : UnitList U) (h : ℕ) (h>0 : 0 < h) (len : length U ≡ h + h)
         (neg : (⊖ 𝟙) ≢ 𝟙) where

  open UnitList units using (nonzero; unique; complete)

  Square : A → Set
  Square a = Σ A λ y → y ⊗ y ≡ a

  -- Every nonzero a satisfies (a^h)² = a^(h+h) = 1.
  half-sq : ∀ {a} → a ≢ 𝟘 → (a ^ h) ⊗ (a ^ h) ≡ 𝟙
  half-sq {a} a≢0 = trans (sym (^-homo-* a h h)) (trans (cong (a ^_) (sym len)) (fermat units a≢0))

  -- A generator g of the cyclic group U, with g^h = −1.
  generator : Σ A λ g → (g ≢ 𝟘) × ((g ^ h ≡ (⊖ 𝟙)) × (∀ x → x ≢ 𝟘 → Σ ℕ λ k → g ^ k ≡ x))
  generator with exists-order units
  ... | g , g∈U , og = g , g≢0 , gh , λ x x≢0 → power-of (cover g≢0 og x (fermat units x≢0))
    where
    g≢0 : g ≢ 𝟘
    g≢0 = nz nonzero g∈U
    power-of : ∀ {x} → Σ ℕ (λ k → (k < length U) × (g ^ k ≡ x)) → Σ ℕ (λ k → g ^ k ≡ x)
    power-of (k , _ , gk) = k , gk
    gh : g ^ h ≡ (⊖ 𝟙)
    gh with sq1 (half-sq g≢0)
    ... | inj₂ e = e
    ... | inj₁ e = ⊥-elim (ℕP.<⇒≢ h>0 (sym (proj₂ (proj₂ og) h
                      (subst (h <_) (sym len) (ℕP.m<m+n h h>0)) e)))

  -- A nonsquare exists.
  nonsquare : Σ A λ a → (a ≢ 𝟘) × (a ^ h ≢ 𝟙)
  nonsquare with generator
  ... | g , g≢0 , gh , _ = g , g≢0 , λ e → neg (trans (sym gh) e)

  -- For a ≠ 0: a^h = 1 or a^h = −1.
  euler-dichotomy : ∀ {a} → a ≢ 𝟘 → (a ^ h ≡ 𝟙) ⊎ (a ^ h ≡ (⊖ 𝟙))
  euler-dichotomy a≢0 = sq1 (half-sq a≢0)

  pow-swap : ∀ g k → (g ^ k) ^ h ≡ (g ^ h) ^ k
  pow-swap g k = trans (^-assocʳ g k h) (trans (cong (g ^_) (ℕP.*-comm k h)) (sym (^-assocʳ g h k)))

  -- Euler's criterion: for a ≠ 0, a^h = 1 iff a is a square.
  euler : ∀ {a} → a ≢ 𝟘 → (a ^ h ≡ 𝟙 → Square a) × (Square a → a ^ h ≡ 𝟙)
  euler {a} a≢0 = to , from
    where
    from : Square a → a ^ h ≡ 𝟙
    from (y , refl) = trans (^-distrib-* y y h) (trans (sym (^-homo-* y h h))
      (trans (cong (y ^_) (sym len)) (fermat units y≢0)))
      where y≢0 : y ≢ 𝟘
            y≢0 e = a≢0 (trans (cong₂ _⊗_ e e) (zeroˡ 𝟘))
    to : a ^ h ≡ 𝟙 → Square a
    to ah1 with generator
    ... | g , g≢0 , gh , pw with pw a a≢0
    ... | k , gk with parity k
    ...   | inj₁ (j , refl) = g ^ j , trans (sym (^-homo-* g j j)) gk
    ...   | inj₂ (j , refl) = ⊥-elim (neg (trans (sym (ε-odd j))
              (trans (cong (_^ suc (j + j)) (sym gh))
              (trans (sym (pow-swap g (suc (j + j)))) (trans (cong (_^ h) gk) ah1)))))

  -- For a ≠ 0: a is a nonsquare iff a^h = −1.
  nonsquare-iff : ∀ {a} → a ≢ 𝟘 → ¬ Square a → a ^ h ≡ (⊖ 𝟙)
  nonsquare-iff a≢0 ns with euler-dichotomy a≢0
  ... | inj₂ e = e
  ... | inj₁ e = ⊥-elim (ns (proj₁ (euler a≢0) e))

  ------------------------------------------------------------------------
  -- The quadratic character.

  χ′ : ∀ {a} → Dec (a ≡ 𝟘) → Dec (a ^ h ≡ 𝟙) → ℤ
  χ′ (yes _) _ = + 0
  χ′ (no _) (yes _) = + 1
  χ′ (no _) (no _) = -[1+ 0 ]

  χ : A → ℤ
  χ a = χ′ (a ≟ 𝟘) ((a ^ h) ≟ 𝟙)

  χ-zero : ∀ {a} → a ≡ 𝟘 → χ a ≡ + 0
  χ-zero {a} a0 with a ≟ 𝟘
  ... | yes _ = refl
  ... | no a≢0 = ⊥-elim (a≢0 a0)

  χ-square : ∀ {a} → a ≢ 𝟘 → a ^ h ≡ 𝟙 → χ a ≡ + 1
  χ-square {a} a≢0 ah with a ≟ 𝟘 | (a ^ h) ≟ 𝟙
  ... | yes a0 | _ = ⊥-elim (a≢0 a0)
  ... | no _ | yes _ = refl
  ... | no _ | no ¬ah = ⊥-elim (¬ah ah)

  χ-nonsquare : ∀ {a} → a ≢ 𝟘 → a ^ h ≢ 𝟙 → χ a ≡ -[1+ 0 ]
  χ-nonsquare {a} a≢0 ¬ah with a ≟ 𝟘 | (a ^ h) ≟ 𝟙
  ... | yes a0 | _ = ⊥-elim (a≢0 a0)
  ... | no _ | yes ah = ⊥-elim (¬ah ah)
  ... | no _ | no _ = refl

  -- χ is multiplicative.
  χ-mul : ∀ a b → χ (a ⊗ b) ≡ χ a ℤ.* χ b
  χ-mul a b = go (a ≟ 𝟘) (b ≟ 𝟘)
    where
    go : Dec (a ≡ 𝟘) → Dec (b ≡ 𝟘) → χ (a ⊗ b) ≡ χ a ℤ.* χ b
    go (yes a0) _    = trans (χ-zero (trans (cong (_⊗ b) a0) (zeroˡ b))) (sym (trans (cong (ℤ._* χ b) (χ-zero a0)) (ℤP.*-zeroˡ (χ b))))
    go (no _) (yes b0) = trans (χ-zero (trans (cong (a ⊗_) b0) (zeroʳ a))) (sym (trans (cong (χ a ℤ.*_) (χ-zero b0)) (ℤP.*-zeroʳ (χ a))))
    go (no a≢0) (no b≢0) = both (euler-dichotomy a≢0) (euler-dichotomy b≢0)
      where
      ab≢0 = integral a≢0 b≢0
      ab-h : ∀ {x} → (a ^ h) ⊗ (b ^ h) ≡ x → (a ⊗ b) ^ h ≡ x
      ab-h e = trans (^-distrib-* a b h) e
      nsq : ∀ {c} → c ^ h ≡ (⊖ 𝟙) → c ^ h ≢ 𝟙
      nsq e e′ = neg (trans (sym e) e′)
      both : (a ^ h ≡ 𝟙) ⊎ (a ^ h ≡ (⊖ 𝟙)) → (b ^ h ≡ 𝟙) ⊎ (b ^ h ≡ (⊖ 𝟙)) → χ (a ⊗ b) ≡ χ a ℤ.* χ b
      both (inj₁ ea) (inj₁ eb) = trans (χ-square ab≢0 (ab-h (trans (cong₂ _⊗_ ea eb) (*-identityˡ 𝟙))))
        (sym (cong₂ ℤ._*_ (χ-square a≢0 ea) (χ-square b≢0 eb)))
      both (inj₁ ea) (inj₂ eb) = trans (χ-nonsquare ab≢0 (nsq (ab-h (trans (cong₂ _⊗_ ea eb) (*-identityˡ (⊖ 𝟙))))))
        (sym (cong₂ ℤ._*_ (χ-square a≢0 ea) (χ-nonsquare b≢0 (nsq eb))))
      both (inj₂ ea) (inj₁ eb) = trans (χ-nonsquare ab≢0 (nsq (ab-h (trans (cong₂ _⊗_ ea eb) (*-identityʳ (⊖ 𝟙))))))
        (sym (cong₂ ℤ._*_ (χ-nonsquare a≢0 (nsq ea)) (χ-square b≢0 eb)))
      both (inj₂ ea) (inj₂ eb) = trans (χ-square ab≢0 (ab-h (trans (cong₂ _⊗_ ea eb) ε²)))
        (sym (cong₂ ℤ._*_ (χ-nonsquare a≢0 (nsq ea)) (χ-nonsquare b≢0 (nsq eb))))

  ------------------------------------------------------------------------
  -- Fibres of squaring: #{y ∈ {0} ∪ U : y² = a} = 1 + χ a.

  private
    U₀ : List A
    U₀ = 𝟘 ∷ U

    unique₀ : Unique U₀
    unique₀ = All.map (λ {x} x≢0 e → x≢0 (sym e)) nonzero AllPairs.∷ unique

    half-ring : (⊖ 𝟙) ≢ 𝟙 → ∀ {y} → y ≢ 𝟘 → y ≢ (⊖ y)
    half-ring neg {y} y≢0 e = neg (sym (cancel-add two))
      where
      two : 𝟙 ⊕ 𝟙 ≡ 𝟘
      two with domain (𝟙 ⊕ 𝟙) y (trans (solve 1 (λ y → (con (+ 1) :+ con (+ 1)) :* y := y :+ y) refl y)
                                   (trans (cong (y ⊕_) e) (solve 1 (λ y → y :+ :- y := con (+ 0)) refl y)))
      ... | inj₁ t = t
      ... | inj₂ t = ⊥-elim (y≢0 t)

    neg-nonzero : ∀ {y} → y ≢ 𝟘 → (⊖ y) ≢ 𝟘
    neg-nonzero {y} y≢0 e = y≢0 (trans (solve 1 (λ y → y := :- (:- y)) refl y)
      (trans (cong ⊖_ e) (solve 0 (:- con (+ 0) := con (+ 0)) refl)))

  fibre : ∀ a → + count (λ y → (y ⊗ y) ≟ a) U₀ ≡ (+ 1) ℤ.+ χ a
  fibre a = go (a ≟ 𝟘)
    where
    P? = λ y → (y ⊗ y) ≟ a

    go : Dec (a ≡ 𝟘) → + count P? U₀ ≡ (+ 1) ℤ.+ χ a
    go (yes a0) = trans (cong +_ (count-one P? unique₀ (here refl) (trans (zeroˡ 𝟘) (sym a0)) sol))
                        (sym (cong (ℤ._+_ (+ 1)) (χ-zero a0)))
      where
      sol : ∀ {x} → x ∈ U₀ → x ⊗ x ≡ a → x ≡ 𝟘
      sol {x} _ e with domain x x (trans e a0)
      ... | inj₁ t = t
      ... | inj₂ t = t
    go (no a≢0) = cases (euler-dichotomy a≢0)
      where
      cases : (a ^ h ≡ 𝟙) ⊎ (a ^ h ≡ (⊖ 𝟙)) → + count P? U₀ ≡ (+ 1) ℤ.+ χ a
      cases (inj₁ ah) with proj₁ (euler a≢0) ah
      ... | y , refl = trans (cong +_ (count-two P? unique₀ (there (complete y≢0)) (there (complete (neg-nonzero y≢0)))
                                        (half-ring neg y≢0) refl ⊖y² sol))
                             (sym (cong (ℤ._+_ (+ 1)) (χ-square a≢0 ah)))
        where
        y≢0 : y ≢ 𝟘
        y≢0 e = a≢0 (trans (cong₂ _⊗_ e e) (zeroˡ 𝟘))
        ⊖y² : ((⊖ y) ⊗ (⊖ y)) ≡ y ⊗ y
        ⊖y² = solve 1 (λ y → :- y :* :- y := y :* y) refl y
        sol : ∀ {x} → x ∈ U₀ → x ⊗ x ≡ y ⊗ y → (x ≡ y) ⊎ (x ≡ (⊖ y))
        sol {x} _ E with domain (x ⊕ (⊖ y)) (x ⊕ y) fact
          where
          fact : (x ⊕ (⊖ y)) ⊗ (x ⊕ y) ≡ 𝟘
          fact = trans (solve 2 (λ x y → (x :+ :- y) :* (x :+ y) := x :* x :+ :- (y :* y)) refl x y)
                       (trans (cong (_⊕ (⊖ (y ⊗ y))) E) (solve 1 (λ z → z :+ :- z := con (+ 0)) refl (y ⊗ y)))
        ... | inj₁ t = inj₁ (cancel-sub t)
        ... | inj₂ t = inj₂ (cancel-add t)
      cases (inj₂ ah) = trans (cong +_ (count-zero P? none))
                              (sym (cong (ℤ._+_ (+ 1)) (χ-nonsquare a≢0 (λ e → neg (trans (sym ah) e)))))
        where
        none : ∀ {x} → x ∈ U₀ → ¬ (x ⊗ x ≡ a)
        none (here refl) e = a≢0 (trans (sym e) (zeroˡ 𝟘))
        none {x} (there _) e = neg (trans (sym ah) (proj₂ (euler a≢0) (x , e)))
