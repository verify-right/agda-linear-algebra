{-# OPTIONS --safe --without-K #-}
-- The L-series of the quadratic character: coefficients, degree bound and power sums.
--
-- Setting: `Matrix.QuadraticLVanishing` (R a finite field of odd cardinality enumerated by Fin q,
-- ψ = χ the quadratic character, f₀ monic of degree d = m + 1 = 2j + 1). The weight of a
-- polynomial b is w(b) = W (deg b) b = χ(c^(deg b) · Res(b, f₀)) (`Matrix.ResultantWeight`),
-- where deg b is the computed degree `pdeg`.
--
-- Two sums of w over monic polynomials of degree n agree:
--   * `Lw n`     = Σ_{i : Fin (q^n)} w (monicAt n i)   (`Algebra.Polynomial.MonicWeightedSum`),
--   * `Lcoeff n` = Σ_{v : Vec R n} W n (monicPoly v)   (`Matrix.ResultantWeightVanishing`).
-- `Lw≡Lcoeff` is the bridge, from `vecΣ-Fin`: a sum over Vec R n is a sum over Fin (q^n) via the
-- base-q numeral `Algebra.VecCount.decode`. The combined theorem `L-series`: with L = Σ_n Lw n Tⁿ,
--   * L₀ = 1,
--   * Lw n = 0 for n ≥ d (so L has degree ≤ 2j),
--   * powerSum (L truncated at M) r = −S_r for 1 ≤ r ≤ M, and S_r = Σ_{deg π | r} deg π · w(π)^(r / deg π).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Fin.Base using (Fin; combine)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.List.Base using (List; length; []; _∷_)
import LinearAlgebra.FiniteFieldUnits as FFU

module Matrix.QuadraticLSeries {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {q : ℕ} (to : A → Fin q) (from : Fin q → A)
  (from-to : ∀ x → from (to x) ≡ x) (to-from : ∀ i → to (from i) ≡ i)
  {U : List A} (units : FFU.UnitList isField _≟_ inverse nontrivial U)
  (h : ℕ) (h>0 : 0 ℕ.< h) (len : length U ≡ h ℕ.+ h) (neg : (⊖ 𝟙) ≢ 𝟙)
  (m : ℕ) (g : ℕ → A) (c : A) (j : ℕ) (m≡j+j : m ≡ j ℕ.+ j)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.VectorSum using (vecΣ)
open import Algebra.VectorSumFin to from from-to to-from using (finiteSum)
open import LinearAlgebra.FiniteFieldQuadraticCharacter isField _≟_ inverse nontrivial using (χ-mul)
import Matrix.QuadraticLVanishing isField _≟_ inverse nontrivial to from from-to to-from as QLV

ψ = QLV.ψ units h h>0 len neg m g c j m≡j+j
ψ-one = QLV.ψ-one units h h>0 len neg m g c j m≡j+j
Lcoeff = QLV.Lcoeff units h h>0 len neg m g c j m≡j+j
Lcoeff-zero = QLV.Lcoeff-zero units h h>0 len neg m g c j m≡j+j
Lcoeff-vanishes = QLV.Lcoeff-vanishes units h h>0 len neg m g c j m≡j+j
open import Matrix.ResultantWeight isField m g c ψ (χ-mul units h h>0 len neg) ψ-one
  using (W; W-one; W-cong; W-mul)
open import Matrix.PolynomialMonic isField using (Monic; monic-mul; monicPoly)
  renaming (monic-of to monicᴹ)
import Matrix.PolynomialMonic isField as PM
open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.MonicCount isField _≟_ inverse using (MonicOf; monic-of-degree)
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial using (module Search)
open import Algebra.Polynomial.MonicMultiples isField _≟_ inverse nontrivial to from from-to to-from
  using (monicAt-of)
import Algebra.VecCount as VC
import Data.Vec.Base as V
open V using (Vec)
open import Data.Fin.Base using (Fin)
import Data.Integer.Properties as ℤP
open import Polynomial.LogDerivative ℤP.+-*-commutativeRing using (series)
open import Polynomial.PowerSumRecursion ℤP.+-*-commutativeRing using (powerSum)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as ℕP
open Search to from from-to using (monicAt)

private module K = CommutativeRing Ring

------------------------------------------------------------------------
-- The degree of a polynomial, searched downward from its length.

go : Poly → ℕ → ℕ
go p zero = 0
go p (suc k) with coeff p (suc k) ≟ 𝟘
... | yes _ = go p k
... | no _ = suc k

go-zero : ∀ p k → coeff p (suc k) ≡ 𝟘 → go p (suc k) ≡ go p k
go-zero p k z with coeff p (suc k) ≟ 𝟘
... | yes _ = refl
... | no ne = ⊥-elim (ne z)

go-top : ∀ p k → coeff p (suc k) ≢ 𝟘 → go p (suc k) ≡ suc k
go-top p k nz with coeff p (suc k) ≟ 𝟘
... | yes z = ⊥-elim (nz z)
... | no _ = refl

-- Searching from above the last nonzero coefficient changes nothing.
go-stable : ∀ p N → (∀ i → N ℕ.< i → coeff p i ≡ 𝟘) → ∀ k → go p (N ℕ.+ k) ≡ go p N
go-stable p N z zero = cong (go p) (ℕP.+-identityʳ N)
go-stable p N z (suc k) = trans (cong (go p) (ℕP.+-suc N k))
  (trans (go-zero p (N ℕ.+ k) (z _ (ℕP.≤-trans (ℕP.n<1+n N) (ℕP.m≤m+n (suc N) k)))) (go-stable p N z k))

go-cong : ∀ {p r} → (∀ i → coeff p i ≡ coeff r i) → ∀ N → go p N ≡ go r N
go-cong e zero = refl
go-cong {p} {r} e (suc N) with coeff p (suc N) ≟ 𝟘 | coeff r (suc N) ≟ 𝟘
... | yes _ | yes _ = go-cong e N
... | no _ | no _ = refl
... | yes a | no b = ⊥-elim (b (trans (sym (e (suc N))) a))
... | no a | yes b = ⊥-elim (a (trans (e (suc N)) b))

coeff-long : ∀ p i → length p ℕ.≤ i → coeff p i ≡ 𝟘
coeff-long [] i _ = refl
coeff-long (x ∷ p) (suc i) (ℕ.s≤s le) = coeff-long p i le

pdeg : Poly → ℕ
pdeg p = go p (length p)

pdeg-long : ∀ p N → (∀ i → N ℕ.< i → coeff p i ≡ 𝟘) → pdeg p ≡ go p N
pdeg-long p N z = trans (sym (go-stable p (length p) long N))
  (trans (cong (go p) (ℕP.+-comm (length p) N)) (go-stable p N z (length p)))
  where long = λ i lt → coeff-long p i (ℕP.<⇒≤ lt)

pdeg-cong : ∀ {p r} → p ≈ₚ r → pdeg p ≡ pdeg r
pdeg-cong {p} {r} e = trans (pdeg-long p N zp) (trans (go-cong (at e) N) (sym (pdeg-long r N zr)))
  where
  N = length r ℕ.+ length p
  zp : ∀ i → N ℕ.< i → coeff p i ≡ 𝟘
  zp i lt = coeff-long p i (ℕP.≤-trans (ℕP.m≤n+m _ _) (ℕP.<⇒≤ lt))
  zr : ∀ i → N ℕ.< i → coeff r i ≡ 𝟘
  zr i lt = coeff-long r i (ℕP.≤-trans (ℕP.m≤m+n _ _) (ℕP.<⇒≤ lt))

-- `go` of a monic polynomial is its degree.
go-monic : ∀ {p n} → MonicOf p n → go p n ≡ n
go-monic {p} {zero} M = refl
go-monic {p} {suc n} M = go-top p n (λ z → nontrivial (trans (sym (MonicOf.top M)) z))

pdeg-monic : ∀ {p n} → MonicOf p n → pdeg p ≡ n
pdeg-monic {p} {n} M = trans (pdeg-long p n (MonicOf.above M)) (go-monic M)

toMonic : ∀ {p n} → MonicOf p n → Monic p n
toMonic M = monicᴹ (MonicOf.top M) (MonicOf.above M)

fromMonic : ∀ {p n} → Monic p n → MonicOf p n
fromMonic M = monic-of-degree (PM.Monic.top M) (PM.Monic.above M)

------------------------------------------------------------------------
-- The weight w(b) = W (deg b) b.

w : Poly → ℤ
w p = W (pdeg p) p

w-monic : ∀ {p n} → MonicOf p n → w p ≡ W n p
w-monic {p} M = cong (λ k → W k p) (pdeg-monic M)

w-cong : ∀ {p r} → p ≈ₚ r → w p ≡ w r
w-cong {p} {r} e = trans (cong (λ k → W k p) (pdeg-cong e)) (W-cong (pdeg r) e)

w-one : w (const 1#) ≡ ℤ.+ 1
w-one = trans (w-monic (monic-of-degree {const 1#} {0} refl (λ { (suc i) _ → refl }))) W-one

w-* : ∀ {p r a b} → MonicOf p a → MonicOf r b → w (p *ₚ r) ≡ w p ℤ.* w r
w-* {p} {r} {a} {b} P R = trans (w-monic (fromMonic (monic-mul a (toMonic P) (toMonic R))))
  (trans (W-mul a b p r) (cong₂ ℤ._*_ (sym (w-monic P)) (sym (w-monic R))))

------------------------------------------------------------------------
-- The bridge: sums over Vec R n and over Fin (q ^ n).

open import Algebra.FinSumBlocks ℤP.+-0-monoid using (sum-*)
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS

vecΣ-Fin : ∀ n (F : Vec A n → ℤ) →
  vecΣ finiteSum n F ≡ MS.sum (λ (i : Fin (q ^ n)) → F (V.map from (VC.decode q n i)))
vecΣ-Fin zero F = sym (ℤP.+-identityʳ _)
vecΣ-Fin (suc n) F = trans (MS.sum-cong-≗ (λ i → vecΣ-Fin n (λ v → F (from i V.∷ v))))
  (sym (trans (sum-* q (q ^ n) (λ k → F (V.map from (VC.decode q (suc n) k)))) (MS.sum-cong-≗ (λ i → MS.sum-cong-≗ (λ k →
    cong (λ v → F (V.map from v)) (VC.decode-combine i k))))))

open import Algebra.Polynomial.MonicWeightedSum isField _≟_ inverse nontrivial to from from-to to-from
  using (module Weighted)
open Weighted ℤP.+-*-commutativeRing w w-cong w-one w-* public

Lw≡Lcoeff : ∀ n → Lw n ≡ Lcoeff n
Lw≡Lcoeff n = sym (trans (vecΣ-Fin n (λ v → W n (monicPoly v)))
  (MS.sum-cong-≗ (λ i → sym (w-monic (monicAt-of n i)))))

------------------------------------------------------------------------
-- The combined theorem for L(T) = Σ_n Lw n Tⁿ.

L-zero : Lw 0 ≡ ℤ.+ 1
L-zero = Lw-zero

-- No coefficients in degrees n ≥ d = m + 1 = 2j + 1, so deg L ≤ 2j.
L-vanishes : ∀ k → suc m ℕ.≤ k → Lw k ≡ ℤ.+ 0
L-vanishes k le = trans (Lw≡Lcoeff k) (Lcoeff-vanishes k le)

series-cong : ∀ N {f f′ : ℕ → ℤ} → (∀ n → f n ≡ f′ n) → series N f ≡ series N f′
series-cong zero e = refl
series-cong (suc N) e = cong₂ _∷_ (e 0) (series-cong N (λ n → e (suc n)))

-- The power sums of L, truncated at degree M, are −S_r for 1 ≤ r ≤ M.
L-powerSum : ∀ M r → r ℕ.< M →
  powerSum (series (suc M) Lcoeff) (suc r) ≡ ℤ.- S (suc r)
L-powerSum M r lt = trans (cong (λ L → powerSum L (suc r)) (series-cong (suc M) (λ n → sym (Lw≡Lcoeff n))))
  (point-identity M r lt)

-- S_r = Σ_{π, deg π | r} deg π · w(π)^(r / deg π).
L-powerSum-divisor : ∀ M r → r ℕ.< M →
  powerSum (series (suc M) Lcoeff) (suc r) ≡ ℤ.- Sdiv (suc r)
L-powerSum-divisor M r lt = trans (L-powerSum M r lt) (cong ℤ.-_ (S-divisor (suc r)))
