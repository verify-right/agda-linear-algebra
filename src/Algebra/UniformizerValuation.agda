{-# OPTIONS --safe --without-K #-}
-- π-adic valuation on an effective integral domain with a supplied uniformizer.
--
-- Data (`Uniformizer`): a nonzero non-unit element π; a decidable test, with witness,
-- of whether π divides x; a size ν that strictly drops when a nonzero x = π·y
-- is divided by π (the termination certificate); and primality of π
-- (π ∣ ab ⇒ π ∣ a or π ∣ b), needed only for multiplicativity.
--
-- For x ≠ 0, repeated exact division by π gives x = πᵉ·u with π ∤ u
-- (`factorize`). Results:
--   * `divides⇔`: πᵏ ∣ x ⟺ k ≤ e, so e is determined by x (`exponent-unique`);
--   * `valuation-mul`: v(xy) = v(x) + v(y);
--   * `valuation-dvd`: x ∣ y ⇒ v(x) ≤ v(y);
--   * `valuation-ultrametric`: v(x+y) ≥ min(v(x), v(y)) for x, y, x+y ≠ 0.
-- Nothing here uses a Euclidean structure. Zero is excluded from the domain
-- of v (v(0) = ∞). Instances (not yet constructed here): ℤ at a prime p with
-- ν = |·|, and F[X] at an irreducible π with ν = degree + 1.
-- Generalizes NumberTheory.IntegerValuation (agda-number-theory) from ℤ.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. VII, §1 (discrete valuation
--   rings); J.-P. Serre, Local Fields, Ch. I, §1.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s) renaming (_+_ to _+ℕ_; _⊓_ to _⊓ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
import Algebra.Properties.Ring as RingProps
import Algebra.Properties.CommutativeSemigroup
open import Algebra.Bundles using (CommutativeMonoid)
open import Level using (_⊔_)
module Algebra.UniformizerValuation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R

-- π divides … in the sense a ∣ b ⟺ b = a·x.
Dvd : Carrier → Carrier → Set (c ⊔ ℓ)
Dvd a b = ∃ λ x → b ≈ a * x

open SetoidReasoning setoid
open RingProps ring using (-‿distribʳ-*)

record Uniformizer : Set (c ⊔ ℓ) where
  field
    π : Carrier
    π≢0 : ¬ (π ≈ 0#)
    nonunit : ¬ Dvd π 1#
    integral : ∀ {a b} → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#
    prime : ∀ {a b} → Dvd π (a * b) → Dvd π a ⊎ Dvd π b
    div? : ∀ x → Dec (Dvd π x)
    ν : Carrier → ℕ
    shrink : ∀ {x y} → ¬ (x ≈ 0#) → x ≈ π * y → ν y < ν x

module _ (U : Uniformizer) where
  open Uniformizer U

  πpow : ℕ → Carrier
  πpow zero = 1#
  πpow (suc k) = π * πpow k

  πpow-+ : ∀ a b → πpow (a +ℕ b) ≈ πpow a * πpow b
  πpow-+ zero b = sym (*-identityˡ _)
  πpow-+ (suc a) b = trans (*-congˡ (πpow-+ a b)) (sym (*-assoc _ _ _))

  -- π is cancellable: R is a domain and π ≠ 0.
  cancel : ∀ {a b} → π * a ≈ π * b → a ≈ b
  cancel {a} {b} eq with integral {π} {a + - b} step
    where
      step : π * (a + - b) ≈ 0#
      step = begin
        π * (a + - b)     ≈⟨ distribˡ _ _ _ ⟩
        π * a + π * - b   ≈⟨ +-congˡ (sym (-‿distribʳ-* π b)) ⟩
        π * a + - (π * b) ≈⟨ +-cong eq (-‿cong refl) ⟩
        π * b + - (π * b) ≈⟨ -‿inverseʳ _ ⟩
        0# ∎
  ... | inj₁ π≈0 = ⊥-elim (π≢0 π≈0)
  ... | inj₂ a-b≈0 = begin
        a ≈⟨ sym (+-identityʳ a) ⟩
        a + 0# ≈⟨ +-congˡ (sym (-‿inverseˡ b)) ⟩
        a + (- b + b) ≈⟨ sym (+-assoc _ _ _) ⟩
        (a + - b) + b ≈⟨ +-congʳ a-b≈0 ⟩
        0# + b ≈⟨ +-identityˡ b ⟩
        b ∎

  -- x ≠ 0 and x = π·y force y ≠ 0.
  nz-quot : ∀ {x y} → ¬ (x ≈ 0#) → x ≈ π * y → ¬ (y ≈ 0#)
  nz-quot x≢0 eq y≈0 = x≢0 (trans eq (trans (*-congˡ y≈0) (zeroʳ π)))

  record Factorization (x : Carrier) : Set (c ⊔ ℓ) where
    field
      exponent : ℕ
      unit : Carrier
      equation : x ≈ πpow exponent * unit
      coprime : ¬ Dvd π unit
  open Factorization public

  -- Repeated exact division by π; ν is the termination certificate.
  factorize′ : ∀ n x → ¬ (x ≈ 0#) → ν x ≤ n → Factorization x
  factorize′ n x x≢0 le with div? x
  ... | no ¬d = record { exponent = 0 ; unit = x
                       ; equation = sym (*-identityˡ x) ; coprime = ¬d }
  factorize′ zero x x≢0 le | yes (y , eq) = ⊥-elim (ℕP.n≮0 (ℕP.<-≤-trans (shrink x≢0 eq) le) )
  factorize′ (suc n) x x≢0 le | yes (y , eq) =
    let F = factorize′ n y (nz-quot x≢0 eq) (ℕP.≤-pred (ℕP.<-≤-trans (shrink x≢0 eq) le))
    in record { exponent = suc (exponent F) ; unit = unit F
              ; equation = trans eq (trans (*-congˡ (equation F)) (sym (*-assoc _ _ _)))
              ; coprime = coprime F }

  factorize : ∀ x → ¬ (x ≈ 0#) → Factorization x
  factorize x x≢0 = factorize′ (ν x) x x≢0 ℕP.≤-refl

  valuation : ∀ x → ¬ (x ≈ 0#) → ℕ
  valuation x x≢0 = exponent (factorize x x≢0)

  -- Uniqueness of the exponent.
  exponent-unique : ∀ {e f u v} → ¬ Dvd π u → ¬ Dvd π v →
    πpow e * u ≈ πpow f * v → e P.≡ f
  exponent-unique {zero} {zero} _ _ _ = P.refl
  exponent-unique {zero} {suc f} {u} {v} ¬u _ eq =
    ⊥-elim (¬u (πpow f * v , trans (sym (*-identityˡ u)) (trans eq (*-assoc _ _ _))))
  exponent-unique {suc e} {zero} {u} {v} _ ¬v eq =
    ⊥-elim (¬v (πpow e * u , trans (sym (*-identityˡ v)) (trans (sym eq) (*-assoc _ _ _))))
  exponent-unique {suc e} {suc f} ¬u ¬v eq =
    P.cong suc (exponent-unique ¬u ¬v
      (cancel (trans (sym (*-assoc _ _ _)) (trans eq (*-assoc _ _ _)))))

  private
    module CS = Algebra.Properties.CommutativeSemigroup
                  (CommutativeMonoid.commutativeSemigroup *-commutativeMonoid)

  -- πᵏ ∣ x ⟺ k ≤ v(x).
  divides⇒≤ : ∀ x (x≢0 : ¬ (x ≈ 0#)) k → Dvd (πpow k) x → k ≤ valuation x x≢0
  divides⇒≤ x x≢0 k (w , eq) = P.subst (k ≤_) (P.sym e≡) (ℕP.m≤m+n k (exponent Fw))
    where
      F = factorize x x≢0
      w≢0 : ¬ (w ≈ 0#)
      w≢0 w≈0 = x≢0 (trans eq (trans (*-congˡ w≈0) (zeroʳ _)))
      Fw = factorize w w≢0
      step : πpow (exponent F) * unit F ≈ πpow (k +ℕ exponent Fw) * unit Fw
      step = begin
        πpow (exponent F) * unit F ≈⟨ sym (equation F) ⟩
        x ≈⟨ eq ⟩
        πpow k * w ≈⟨ *-congˡ (equation Fw) ⟩
        πpow k * (πpow (exponent Fw) * unit Fw) ≈⟨ sym (*-assoc _ _ _) ⟩
        (πpow k * πpow (exponent Fw)) * unit Fw ≈⟨ *-congʳ (sym (πpow-+ k _)) ⟩
        πpow (k +ℕ exponent Fw) * unit Fw ∎
      e≡ : valuation x x≢0 P.≡ k +ℕ exponent Fw
      e≡ = exponent-unique (coprime F) (coprime Fw) step

  ≤⇒divides : ∀ x (x≢0 : ¬ (x ≈ 0#)) k → k ≤ valuation x x≢0 → Dvd (πpow k) x
  ≤⇒divides x x≢0 k le with ℕP.m≤n⇒∃[o]m+o≡n le
  ... | d , k+d≡e = πpow d * unit F , (begin
        x ≈⟨ equation F ⟩
        πpow (exponent F) * unit F ≈⟨ *-congʳ (reflexive (P.cong πpow (P.sym k+d≡e))) ⟩
        πpow (k +ℕ d) * unit F ≈⟨ *-congʳ (πpow-+ k d) ⟩
        (πpow k * πpow d) * unit F ≈⟨ *-assoc _ _ _ ⟩
        πpow k * (πpow d * unit F) ∎)
    where F = factorize x x≢0

  *-nz : ∀ {x y} → ¬ (x ≈ 0#) → ¬ (y ≈ 0#) → ¬ (x * y ≈ 0#)
  *-nz x≢0 y≢0 xy≈0 with integral xy≈0
  ... | inj₁ p = x≢0 p
  ... | inj₂ p = y≢0 p

  -- v(xy) = v(x) + v(y).
  valuation-mul : ∀ x y (x≢0 : ¬ (x ≈ 0#)) (y≢0 : ¬ (y ≈ 0#)) →
    valuation (x * y) (*-nz x≢0 y≢0) P.≡ valuation x x≢0 +ℕ valuation y y≢0
  valuation-mul x y x≢0 y≢0 = exponent-unique (coprime Fxy) cop eqs
    where
      Fx = factorize x x≢0
      Fy = factorize y y≢0
      Fxy = factorize (x * y) (*-nz x≢0 y≢0)
      cop : ¬ Dvd π (unit Fx * unit Fy)
      cop d with prime d
      ... | inj₁ d₁ = coprime Fx d₁
      ... | inj₂ d₂ = coprime Fy d₂
      step : x * y ≈ πpow (exponent Fx +ℕ exponent Fy) * (unit Fx * unit Fy)
      step = begin
        x * y ≈⟨ *-cong (equation Fx) (equation Fy) ⟩
        (πpow (exponent Fx) * unit Fx) * (πpow (exponent Fy) * unit Fy) ≈⟨ CS.medial _ _ _ _ ⟩
        (πpow (exponent Fx) * πpow (exponent Fy)) * (unit Fx * unit Fy) ≈⟨ *-congʳ (sym (πpow-+ (exponent Fx) (exponent Fy))) ⟩
        πpow (exponent Fx +ℕ exponent Fy) * (unit Fx * unit Fy) ∎
      -- πpow (v xy) * unit Fxy ≈ x*y ≈ πpow (ex+ey) * (ux*uy)
      eqs : πpow (exponent Fxy) * unit Fxy ≈ πpow (exponent Fx +ℕ exponent Fy) * (unit Fx * unit Fy)
      eqs = trans (sym (equation Fxy)) step
      sym′ : πpow (exponent Fx +ℕ exponent Fy) * (unit Fx * unit Fy) ≈ πpow (exponent Fxy) * unit Fxy
      sym′ = sym eqs

  -- x ∣ y ⇒ v(x) ≤ v(y).
  valuation-dvd : ∀ x y (x≢0 : ¬ (x ≈ 0#)) (y≢0 : ¬ (y ≈ 0#)) →
    Dvd x y → valuation x x≢0 ≤ valuation y y≢0
  valuation-dvd x y x≢0 y≢0 (z , y≈xz) with ≤⇒divides x x≢0 (valuation x x≢0) ℕP.≤-refl
  ... | w , x≈ = divides⇒≤ y y≢0 (valuation x x≢0) (w * z , (begin
        y ≈⟨ y≈xz ⟩
        x * z ≈⟨ *-congʳ x≈ ⟩
        (πpow (valuation x x≢0) * w) * z ≈⟨ *-assoc _ _ _ ⟩
        πpow (valuation x x≢0) * (w * z) ∎))

  -- v(x + y) ≥ min (v x, v y).
  valuation-ultrametric : ∀ x y (x≢0 : ¬ (x ≈ 0#)) (y≢0 : ¬ (y ≈ 0#))
    (s≢0 : ¬ (x + y ≈ 0#)) →
    valuation x x≢0 ⊓ℕ valuation y y≢0 ≤ valuation (x + y) s≢0
  valuation-ultrametric x y x≢0 y≢0 s≢0
    with ≤⇒divides x x≢0 (valuation x x≢0 ⊓ℕ valuation y y≢0) (ℕP.m⊓n≤m _ _)
       | ≤⇒divides y y≢0 (valuation x x≢0 ⊓ℕ valuation y y≢0) (ℕP.m⊓n≤n _ _)
  ... | a , x≈ | b , y≈ = divides⇒≤ (x + y) s≢0 (valuation x x≢0 ⊓ℕ valuation y y≢0) (a + b , (begin
        x + y ≈⟨ +-cong x≈ y≈ ⟩
        πpow (valuation x x≢0 ⊓ℕ valuation y y≢0) * a + πpow (valuation x x≢0 ⊓ℕ valuation y y≢0) * b ≈⟨ sym (distribˡ _ _ _) ⟩
        πpow (valuation x x≢0 ⊓ℕ valuation y y≢0) * (a + b) ∎))

  -- v(1) = 0, because π is not a unit.
  valuation-one : ∀ (1≢0 : ¬ (1# ≈ 0#)) → valuation 1# 1≢0 P.≡ 0
  valuation-one 1≢0 = exponent-unique {u = unit F} {v = 1#} (coprime F) nonunit
    (trans (sym (equation F)) (sym (*-identityˡ 1#)))
    where F = factorize 1# 1≢0

  -- πᵉ ≠ 0, and v(πᵉ) = e: the length of the cyclic module R/(πᵉ) is e.
  πpow-nz : ∀ e → ¬ (πpow e ≈ 0#)
  πpow-nz zero 1≈0 = π≢0 (trans (sym (*-identityʳ π)) (trans (*-congˡ 1≈0) (zeroʳ π)))
  πpow-nz (suc e) = *-nz π≢0 (πpow-nz e)

  valuation-πpow : ∀ e (nz : ¬ (πpow e ≈ 0#)) → valuation (πpow e) nz P.≡ e
  valuation-πpow e nz = exponent-unique {u = unit F} {v = 1#} (coprime F) nonunit
    (trans (sym (equation F)) (sym (*-identityʳ (πpow e))))
    where F = factorize (πpow e) nz
