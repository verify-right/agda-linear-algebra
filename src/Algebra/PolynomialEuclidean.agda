{-# OPTIONS --safe --without-K #-}
-- F[X] as an effective Euclidean domain, for a discrete field F.
--
-- Measure: ν p = 0 for p = 0 and ν p = 1 + deg p otherwise, so that ν
-- respects coefficientwise equality (the list length does not: [0] and []
-- are equal polynomials of different lengths).
--   * division with remainder is `Algebra.Polynomial.Euclid.divide`;
--   * ν a ≤ ν (a·b) because deg(a·b) = deg a + deg b over a domain;
--   * a proper divisor has strictly smaller measure: if a = b·x with a ≠ 0
--     and a ∤ b, then deg x > 0, since a nonzero constant is a unit.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. IV, §1,
--   Theorem 1.1 (division algorithm) and Ch. II, §5.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.PolynomialEuclidean {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at; leading; above; Zero; View; view; zero-poly; degree; degree-cong; degree-unique; degree-nonzero; _≈?_; module Domain)
open import Algebra.Polynomial.Euclid isField _≟_ inverse using (Division; divide; module Division)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.EuclideanDomain polyRing using (Euclidean)
open import Algebra.EuclideanMeasure polyRing using (Measure)

private
  module F = CommutativeRing Ring
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  integral = LinearAlgebra.FieldIntegral.integral isField inverse
    where import LinearAlgebra.FieldIntegral
  open Domain integral using (degree-*)

-- The measure: 1 + degree, and 0 for the zero polynomial. It is defined
-- through the view so that it reduces when the view is matched.
size : ∀ {p} → View p → ℕ
size (zero-poly _) = 0
size (degree d _ _) = suc d

ν : Poly → ℕ
ν p = size (view p)

-- Specifications of ν, which determine it independently of the view.
ν-zero : ∀ {p} → Zero p → ν p ≡ 0
ν-zero {p} = go (view p)
  where
  go : (v : View p) → Zero p → size v ≡ 0
  go (zero-poly _) _ = P.refl
  go (degree d D _) z = ⊥-elim (degree-nonzero D z)

ν-degree : ∀ {p d} → Degree p d → ν p ≡ suc d
ν-degree {p} {d} = go (view p)
  where
  go : (v : View p) → Degree p d → size v ≡ suc d
  go (zero-poly z) D = ⊥-elim (degree-nonzero D z)
  go (degree e Dₑ _) D = P.cong suc (P.sym (degree-unique D Dₑ))

ν-respects : ∀ {p q} → p ≈ₚ q → ν p ≡ ν q
ν-respects {p} {q} e = go (view p)
  where
  go : (v : View p) → size v ≡ ν q
  go (zero-poly z) = P.sym (ν-zero (≈-trans (≈-sym e) z))
  go (degree d D _) = P.sym (ν-degree (degree-cong e D))


------------------------------------------------------------------------
-- Division with remainder.

euclidean : Euclidean
euclidean = record
  { ν = ν
  ; zero? = λ p → p ≈? []
  ; divmod = division
  }
  where
  division : ∀ a b → ¬ (b ≈ₚ []) → Σ Poly λ q → Σ Poly λ r → (a ≈ₚ b *ₚ q +ₚ r) × ((r ≈ₚ []) ⊎ (ν r < ν b))
  division a b b≢0 = go (view b)
    where
    go : (v : View b) → Σ Poly λ q → Σ Poly λ r → (a ≈ₚ b *ₚ q +ₚ r) × ((r ≈ₚ []) ⊎ (ν r < size v))
    go (zero-poly z) = ⊥-elim (b≢0 z)
    go (degree d D lt) = Division.quotient Dv , Division.remainder Dv
      , ≈-trans (Division.equation Dv) (+-cong (*-comm (Division.quotient Dv) b) ≈-refl)
      , inj₂ small
      where
      Dv = divide a b D
      -- The remainder has length d, so its degree is below d.
      small : ν (Division.remainder Dv) < suc d
      small = s≤s (ℕP.≤-trans (bound (view (Division.remainder Dv))) (ℕP.≤-reflexive (Division.short Dv)))
        where
        bound : (w : View (Division.remainder Dv)) → size w ≤ length (Division.remainder Dv)
        bound (zero-poly _) = z≤n
        bound (degree e _ e<len) = e<len

------------------------------------------------------------------------
-- The measure conditions.

private
  -- A polynomial of degree 0 is its constant term.
  degree-0 : ∀ {p} → Degree p 0 → p ≈ₚ const (coeff p 0)
  degree-0 {p} D = coeffs λ { zero → P.refl ; (suc n) → above D (suc n) (s≤s z≤n) }

  -- Multiplying by 1 changes nothing.
  scale-one : ∀ p → 1# · p ≈ₚ p
  scale-one p = coeffs λ n → P.trans (coeff-· 1# p n) (F.*-identityˡ (coeff p n))

  -- A nonzero constant is a unit: from a = b·c with c a nonzero constant,
  -- b = a·c⁻¹.
  unit-divides : ∀ a b c → ¬ (c ≡ 0#) → a ≈ₚ b *ₚ const c → Σ Poly λ y → b ≈ₚ a *ₚ y
  unit-divides a b c c≢0 e = const ci , ≈-sym (begin
    a *ₚ const ci              ≈⟨ *-cong e ≈-refl ⟩
    (b *ₚ const c) *ₚ const ci ≈⟨ *-cong (*-const b c) ≈-refl ⟩
    (c · b) *ₚ const ci        ≈⟨ *-const (c · b) ci ⟩
    ci · (c · b)               ≈⟨ ·-· ci c b ⟩
    (ci * c) · b               ≈⟨ ·-cong (P.trans (F.*-comm ci c) c·ci) ≈-refl ⟩
    1# · b                     ≈⟨ scale-one b ⟩
    b ∎)
    where
    open import Relation.Binary.Reasoning.Setoid (record { Carrier = Poly ; _≈_ = _≈ₚ_ ; isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans } })
    ci = proj₁ (inverse c c≢0)
    c·ci : c * ci ≡ 1#
    c·ci = proj₂ (inverse c c≢0)

measure : Measure euclidean
measure = record { ν-cong = ν-respects ; ν-mul = mul ; strict = smaller }
  where
  nonzero-view : ∀ {p} → ¬ (p ≈ₚ []) → (v : View p) → Σ ℕ λ d → Degree p d
  nonzero-view nz (zero-poly z) = ⊥-elim (nz z)
  nonzero-view nz (degree d D _) = d , D

  mul : ∀ a b → ¬ (a ≈ₚ []) → ¬ (b ≈ₚ []) → ν a ≤ ν (a *ₚ b)
  mul a b a≢0 b≢0 with nonzero-view a≢0 (view a) | nonzero-view b≢0 (view b)
  ... | d , D | e , Eg = ℕP.≤-trans (ℕP.≤-reflexive (ν-degree D))
    (ℕP.≤-trans (s≤s (ℕP.m≤m+n d e)) (ℕP.≤-reflexive (P.sym (ν-degree (degree-* D Eg)))))

  smaller : ∀ {a b} → ¬ (a ≈ₚ []) → (Σ Poly λ x → a ≈ₚ b *ₚ x) →
    ¬ (Σ Poly λ y → b ≈ₚ a *ₚ y) → ν b < ν a
  smaller {a} {b} a≢0 (x , a≈bx) nd with b ≈? [] | x ≈? []
  ... | yes b≈0 | _ = ⊥-elim (a≢0 (≈-trans a≈bx (zero-* x b≈0)))
  ... | no b≢0 | yes x≈0 = ⊥-elim (a≢0 (≈-trans a≈bx (≈-trans (*-cong (≈-refl {b}) x≈0) (zero-*ʳ b))))
    where
    zero-*ʳ : ∀ p → p *ₚ [] ≈ₚ []
    zero-*ʳ p = ≈-trans (*-comm p []) (≈-refl {[]})
  ... | no b≢0 | no x≢0 with nonzero-view b≢0 (view b) | nonzero-view x≢0 (view x)
  ...   | e , Eg | zero , Xd = ⊥-elim (nd (unit-divides a b (coeff x 0) lead
            (≈-trans a≈bx (*-cong (≈-refl {b}) (degree-0 Xd)))))
    where lead = leading Xd
  ...   | e , Eg | suc k , Xd = ℕP.≤-<-trans (ℕP.≤-reflexive (ν-degree Eg))
          (ℕP.<-≤-trans step (ℕP.≤-reflexive (P.sym (ν-degree (degree-cong (≈-sym a≈bx) (degree-* Eg Xd))))))
    where
    -- deg b = e < e + (1 + k) = deg a.
    step : suc e < suc (e ℕ.+ suc k)
    step = s≤s (ℕP.≤-trans (s≤s (ℕP.m≤m+n e k)) (ℕP.≤-reflexive (P.sym (ℕP.+-suc e k))))

------------------------------------------------------------------------
-- The generic Smith algorithm over F[X].

open import Algebra.EuclideanSmith polyRing euclidean measure public
  using (smith; Smith; Result; D; equivalent; normal; off-diagonal; chain)
