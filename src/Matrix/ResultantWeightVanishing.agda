{-# OPTIONS --safe --without-K #-}
-- The coefficients of L(T) = Σ_{b monic} w(b) T^deg b vanish in degrees n ≥ d.
--
-- Setting: `Matrix.ResultantWeight` with f₀ monic of degree d = m + 1 (m = j + j, so
-- d is odd), a multiplicative ψ : R → ℤ, and a unit s with ψ(s) = −1 (a
-- nonsquare when ψ is the quadratic character). For a finite sum Σ over R
-- (`Algebra.VectorSum.FiniteSum`) let
--   Lcoeff n = Σ_{v : Vec R n} W n (monicPoly v).
-- Results:
--   * `Lcoeff-zero`: Lcoeff 0 = 1;
--   * `Lcoeff-vanishes`: Lcoeff n = 0 for every n ≥ d.
-- Proof. Write b = X^n + X^d·h + r with r the d low coefficients and h the
-- n − d high ones. Since X^d·h ≡ E mod f₀ with deg E < d (`Matrix.ResultantBridge.reduction`),
-- W n b = W n (r + E). For fixed h the sum over r is invariant under r ↦ r + E
-- (translation) and under r ↦ s·r, which multiplies det b(C) by s^d, so
-- ψ(s^d) = (−1)^d = −1 (`vecΣ-bij`). Hence the sum over r equals its own
-- negative and is 0. No squarefreeness of f₀ is used.
-- Reference: the argument of the Hasse–Weil numerator for y² = f(x), e.g.
--   Rosen, Number Theory in Function Fields, GTM 210, Springer, 2002, Chapter 4
--   (L-functions of quadratic characters have degree ≤ deg f − 1).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Integer.Base as ℤ using (ℤ)
open import Algebra.VectorSum using (FiniteSum)
module Matrix.ResultantWeightVanishing {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m : ℕ) (g : ℕ → R) (c : R)
  (ψ : R → ℤ)
  (ψ-mul : ∀ x y → ψ (x ⊗ y) ≡ ψ x ℤ.* ψ y)
  (ψ-one : ψ 𝟙 ≡ ℤ.+ 1)
  (FS : FiniteSum R)
  (s s⁻¹ : R) (s⁻¹s : s⁻¹ ⊗ s ≡ 𝟙) (ss⁻¹ : s ⊗ s⁻¹ ≡ 𝟙)
  (ψ-s : ψ s ≡ ℤ.-[1+ 0 ])
  (j : ℕ) (m≡j+j : m ≡ j ℕ.+ j)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base as L using (List; []; _∷_; _++_; length; map)
open import Data.Vec.Base as V using (Vec; toList)
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
import Relation.Binary.Definitions
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as ℕP
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
open import Algebra.VectorSum
open import Matrix.ResultantWeight isRing m g c ψ ψ-mul ψ-one
open import Matrix.PolynomialMonic isRing using (monicPoly)
open import Matrix.Resultant isRing m g using (res; monic)
open import Matrix.ResultantBridge isRing m g using (Xpow; Reduction; reduction; reduced; res-cong)
open import Matrix.Companion Ring m g using (C; n)
open import Matrix.Evaluation isRing C using (ev; ev-·)
open import Matrix.Determinant Ring using (det; det-cong; det-row-scale; ∏)
open FiniteSum FS using (Σ)
private
  module K = CommutativeRing Ring
  module Q = CommutativeRing polyRing


------------------------------------------------------------------------
-- ψ(s^d) = −1 for odd d.

ipow : ℤ → ℕ → ℤ
ipow z zero = ℤ.+ 1
ipow z (suc k) = z ℤ.* ipow z k

ψ-pow : ∀ x k → ψ (pow x k) ≡ ipow (ψ x) k
ψ-pow x zero = ψ-one
ψ-pow x (suc k) = trans (ψ-mul x _) (cong (ψ x ℤ.*_) (ψ-pow x k))

neg-neg : ∀ z → ℤ.-[1+ 0 ] ℤ.* (ℤ.-[1+ 0 ] ℤ.* z) ≡ z
neg-neg z = trans (sym (ℤP.*-assoc ℤ.-[1+ 0 ] ℤ.-[1+ 0 ] z)) (ℤP.*-identityˡ z)

odd-power : ∀ j k → k ≡ j ℕ.+ j → ipow ℤ.-[1+ 0 ] (suc k) ≡ ℤ.-[1+ 0 ]
odd-power zero .zero refl = refl
odd-power (suc j) k eq = trans (cong (λ t → ipow ℤ.-[1+ 0 ] (suc t)) k≡) (trans (neg-neg (ipow ℤ.-[1+ 0 ] (suc (j ℕ.+ j)))) (odd-power j (j ℕ.+ j) refl))
  where
  k≡ : k ≡ suc (suc (j ℕ.+ j))
  k≡ = trans eq (cong suc (ℕP.+-suc j j))

ψ-s^d : ψ (pow s n) ≡ ℤ.-[1+ 0 ]
ψ-s^d = trans (ψ-pow s n) (trans (cong (λ z → ipow z n) ψ-s) (odd-power j m m≡j+j))

------------------------------------------------------------------------
-- Scaling by s multiplies det p(C) by s^d.

∏-const : ∀ k x → ∏ {k} (λ _ → x) ≡ pow x k
∏-const zero x = refl
∏-const (suc k) x = cong (x ⊗_) (∏-const k x)

res-scale : ∀ p → res (s · p) ≡ pow s n ⊗ res p
res-scale p = trans (det-cong (ev-· s p)) (trans (det-row-scale (λ _ → s) (ev p)) (cong (_⊗ res p) (∏-const n s)))

-- The weight of the low part alone.
G : ℕ → Vec R n → ℤ
G k low = ψ (pow c k ⊗ res (toList low))

-- v ↦ s·v coordinatewise, and its inverse.
scaleV : ∀ {k} → Vec R k → Vec R k
scaleV = mapτ FS (λ (_ : ⊤) → s ⊗_) (λ x → x) tt

toList-scaleV : ∀ {k} (v : Vec R k) → toList (scaleV v) ≡ s · toList v
toList-scaleV V.[] = refl
toList-scaleV (x V.∷ v) = cong (s ⊗ x ∷_) (toList-scaleV v)

-- The sum of G over the low part is its own negative, hence 0.
G-scale : ∀ k low → G k (scaleV low) ≡ ℤ.-[1+ 0 ] ℤ.* G k low
G-scale k low = trans (cong (λ r → ψ (pow c k ⊗ r)) (trans (res-cong (≈-reflexive (toList-scaleV low))) (res-scale (toList low))))
  (trans (cong ψ (K-swap (pow c k) (pow s n) (res (toList low)))) (trans (ψ-mul (pow s n) _) (cong (ℤ._* G k low) ψ-s^d)))
  where
  ≈-reflexive : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≈-reflexive refl = ≈-refl
  K-swap : ∀ a b x → a ⊗ (b ⊗ x) ≡ b ⊗ (a ⊗ x)
  K-swap a b x = trans (sym (K.*-assoc a b x)) (trans (cong (_⊗ x) (K.*-comm a b)) (K.*-assoc b a x))

ℤ-self-neg : ∀ z → z ≡ ℤ.-[1+ 0 ] ℤ.* z → z ≡ ℤ.+ 0
ℤ-self-neg z e = aux z (trans e (ℤP.-1*i≡-i z))
  where
  aux : ∀ z → z ≡ ℤ.- z → z ≡ ℤ.+ 0
  aux (ℤ.+ zero) _ = refl
  aux (ℤ.+ suc n) ()
  aux ℤ.-[1+ n ] ()

sum-low-zero : ∀ k → vecΣ FS n (G k) ≡ ℤ.+ 0
sum-low-zero k = ℤ-self-neg _ (trans (sym (vecΣ-bij FS (λ (_ : ⊤) → s ⊗_) (λ _ → s⁻¹ ⊗_) (λ x → x)
    (λ _ x → trans (sym (K.*-assoc s⁻¹ s x)) (trans (cong (_⊗ x) s⁻¹s) (K.*-identityˡ x)))
    (λ _ x → trans (sym (K.*-assoc s s⁻¹ x)) (trans (cong (_⊗ x) ss⁻¹) (K.*-identityˡ x)))
    n tt (G k)))
  (trans (vecΣ-cong FS n (G-scale k)) (vecΣ-scale FS n ℤ.-[1+ 0 ] (G k))))

------------------------------------------------------------------------
-- Translation of the low part by a polynomial E with deg E < d.

shiftV : ∀ {k} → (ℕ → R) → Vec R k → Vec R k
shiftV = mapτ FS (λ (ε : ℕ → R) a → a ⊕ ε 0) (λ ε i → ε (suc i))

coeff-beyond : ∀ (p : List R) i → length p ≤ i → coeff p i ≡ 𝟘
coeff-beyond [] i _ = refl
coeff-beyond (x ∷ p) (suc i) (s≤s le) = coeff-beyond p i le

coeff-shift : ∀ {k} ε (v : Vec R k) i → i ℕ.< k → coeff (toList (shiftV ε v)) i ≡ coeff (toList v) i ⊕ ε i
coeff-shift ε (x V.∷ v) zero _ = refl
coeff-shift ε (x V.∷ v) (suc i) (s≤s lt) = coeff-shift (λ t → ε (suc t)) v i lt

shift-poly : ∀ {k} E (v : Vec R k) → length E ≤ k → toList (shiftV (coeff E) v) ≈ₚ toList v +ₚ E
shift-poly {k} E v le = coeffs go
  where
  len : ∀ (w : Vec R k) {i} → k ≤ i → length (toList w) ≤ i
  len w ki = ℕP.≤-trans (ℕP.≤-reflexive (VP.length-toList w)) ki
  beyond : ∀ {i} → k ≤ i → coeff (toList (shiftV (coeff E) v)) i ≡ coeff (toList v +ₚ E) i
  beyond {i} ki = trans (coeff-beyond (toList (shiftV (coeff E) v)) i (len (shiftV (coeff E) v) ki))
    (sym (trans (coeff-+ (toList v) E i) (trans (cong₂ _⊕_ (coeff-beyond (toList v) i (len v ki)) (coeff-beyond E i (ℕP.≤-trans le ki)))
      (K.+-identityˡ 𝟘))))
  go : ∀ i → coeff (toList (shiftV (coeff E) v)) i ≡ coeff (toList v +ₚ E) i
  go i with ℕP.<-cmp i k
  ... | Relation.Binary.Definitions.tri< lt _ _ = trans (coeff-shift (coeff E) v i lt) (sym (coeff-+ (toList v) E i))
  ... | Relation.Binary.Definitions.tri≈ _ eq _ = beyond (ℕP.≤-reflexive (sym eq))
  ... | Relation.Binary.Definitions.tri> _ _ gt = beyond (ℕP.<⇒≤ gt)

sum-low-shift : ∀ k E → length E ≤ n →
  vecΣ FS n (λ low → ψ (pow c k ⊗ res (toList low +ₚ E))) ≡ ℤ.+ 0
sum-low-shift k E le = trans (trans (vecΣ-cong FS n (λ low → cong (λ r → ψ (pow c k ⊗ r)) (res-cong (≈-sym (shift-poly E low le)))))
  (vecΣ-bij FS (λ (ε : ℕ → R) a → a ⊕ ε 0) (λ ε a → a ⊕ (⊖ ε 0)) (λ ε i → ε (suc i))
    (λ ε x → trans (K.+-assoc x (ε 0) (⊖ (ε 0))) (trans (cong (x ⊕_) (K.-‿inverseʳ (ε 0))) (K.+-identityʳ x)))
    (λ ε x → trans (K.+-assoc x (⊖ (ε 0)) (ε 0)) (trans (cong (x ⊕_) (K.-‿inverseˡ (ε 0))) (K.+-identityʳ x)))
    n (coeff E) (G k))) (sum-low-zero k)

------------------------------------------------------------------------
-- b = (low part) + X^d·(high part), and the weight of b modulo f₀.

decompose : ∀ {d k} (low : Vec R d) (high : Vec R k) →
  monicPoly (low V.++ high) ≈ₚ toList low +ₚ Xpow d *ₚ monicPoly high
decompose {k = k} V.[] high = ≈-sym (≈-trans (+-congˡ-[] _) (Q.*-identityˡ (monicPoly high)))
  where
  +-congˡ-[] : ∀ p → [] +ₚ p ≈ₚ p
  +-congˡ-[] p = ≈-refl
decompose {suc d′} (x V.∷ low) high = ≈-trans (cons-cong refl (decompose low high))
  (≈-trans (cons-cong (sym (K.+-identityʳ x)) ≈-refl)
    (+-cong {x ∷ toList low} {x ∷ toList low} ≈-refl (≈-sym (shift-* (Xpow d′) (monicPoly high)))))

weight-low : ∀ {k} (high : Vec R k) → vecΣ FS n (λ low → W (n ℕ.+ k) (monicPoly (low V.++ high))) ≡ ℤ.+ 0
weight-low {k} high = trans (vecΣ-cong FS n (λ low → trans (W-cong (n ℕ.+ k) (step low)) (W-reduce (n ℕ.+ k) (toList low +ₚ E) quo))) (sum-low-shift (n ℕ.+ k) E short)
  where
  R₀ = reduction (Xpow n *ₚ monicPoly high)
  E = Reduction.remainder R₀
  quo = Reduction.quotient R₀
  short = Reduction.short R₀
  step : ∀ low → monicPoly (low V.++ high) ≈ₚ (toList low +ₚ E) +ₚ quo *ₚ monic
  step low = ≈-trans (decompose low high)
    (≈-trans (+-cong {toList low} {toList low} ≈-refl (≈-trans (Reduction.equation R₀) (+-cong {E} {E} ≈-refl (Q.*-comm monic quo))))
      (≈-sym (Q.+-assoc (toList low) E (quo *ₚ monic))))

------------------------------------------------------------------------
-- The coefficients of L(T).

Lcoeff : ℕ → ℤ
Lcoeff k = vecΣ FS k (λ v → W k (monicPoly v))

-- L has constant term w(1) = 1.
Lcoeff-zero : Lcoeff 0 ≡ ℤ.+ 1
Lcoeff-zero = W-one

-- Degree n ≥ d: the coefficient vanishes.
Lcoeff-shifted : ∀ k → Lcoeff (n ℕ.+ k) ≡ ℤ.+ 0
Lcoeff-shifted k = trans (vecΣ-split FS n k (λ v → W (n ℕ.+ k) (monicPoly v)))
  (trans (vecΣ-swap FS n k (λ low high → W (n ℕ.+ k) (monicPoly (low V.++ high))))
    (trans (vecΣ-cong FS k weight-low) (vecΣ-zero FS k)))

Lcoeff-vanishes : ∀ k → n ℕ.≤ k → Lcoeff k ≡ ℤ.+ 0
Lcoeff-vanishes k le with ℕP.m≤n⇒∃[o]m+o≡n le
... | o , refl = Lcoeff-shifted o
