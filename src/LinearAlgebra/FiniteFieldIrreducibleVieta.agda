{-# OPTIONS --safe --without-K #-}
-- Vieta for the conjugates of a root x of a monic irreducible π.
--
-- Let f ∈ F_q[X] be monic irreducible of degree d = suc ef, K = F_q[X]/(g) = F_{qⁿ} with g
-- irreducible and d ∣ n = suc eg, and x ∈ K a root of π = mapP f (the image of f in K[X]).
--   * `Vieta`: π ≈ Π_{i<d} (X − φ^i x), φ = y ↦ y^q. The conjugates are d distinct roots
--     (`FiniteFieldConjugateDistinct`) of the monic π of degree d, so they are all of its roots
--     and π is their product (`LinearAlgebra.MonicRootFactorization.monic-roots`).
--   * `period`: φ^d x = x. φ^d x is again a root, so it is one of the conjugates φ^i x with i < d;
--     φ^(d−i) x = x would be a period of the image of F_q[X]/(f) smaller than d.
--   * `fixed-map`: polynomials over F_q have coefficients fixed by φ.
-- The consequences for the resultant are in `FiniteFieldIrreducibleResultant`.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14 (roots of an
--   irreducible polynomial are conjugates) and Theorem 2.23 (norm as product of conjugates).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; s≤s; z≤n; pred)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; tabulate; length)
open import Data.List.Properties using (length-tabulate; tabulate-cong)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁻)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (tabulate⁺)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
import Data.Nat.Properties as ℕP
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldIrreducibleVieta {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  where

import LinearAlgebra.FiniteFieldBaseChange
module BC = LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J
import LinearAlgebra.FiniteFieldConjugates isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as CJ
import LinearAlgebra.FiniteFieldConjugateDistinct isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as CD
import LinearAlgebra.FiniteFieldIrreducibleRoots
module IR = LinearAlgebra.FiniteFieldIrreducibleRoots isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F g eg J using (frob^; frob^-pow)
open TowerExtension g eg J using (multF; module Frobenius)
import Algebra.Polynomial.MonogenicField isFieldF FP._≟_ inverseF as MF
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import Algebra.Polynomial.Base
module PF = Algebra.Polynomial.Base isFieldF
import Algebra.Polynomial.Base
module PK = Algebra.Polynomial.Base TG.isField
open import Algebra.Polynomial.Base TG.isField using (_≈ₚ_; ≈-refl; ≈-trans; ≈-sym)
import Algebra.Polynomial.Degree isFieldF FP._≟_ as DF
open import Algebra.Polynomial.MonicCount TG.isField FP._≟_ TG.inverse using (MonicOf; monic-of-degree)
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)
open import Algebra.Bundles using (CommutativeRing)
import Matrix.Resultant as Resultant
open import Matrix.ResultantRoot TG.isField using (linProd)
import LinearAlgebra.MonicRootFactorization TG.isField FP._≟_ TG.inverse TG.nontrivial as MRF

-- The ring record is written out, as in `FiniteFieldResultantNorm`, so that the two copies of `_^_` agree
-- syntactically. With a named ring Agda unfolds them in the tower field: 88 s instead of 19 s.
open import Algebra.Properties.CommutativeSemiring.Exp
  (CommutativeRing.commutativeSemiring (record { isCommutativeRing = TG.isField })) public using () renaming (_^_ to _^ᴬ_)
open Powers TG.isField using (pow≡^)

IsRoot : TG.K → Set
IsRoot = IR.IsRoot

-- The field has a zero, so q = suc (pred q).
suc-pred : ∀ {n} → Fin n → n ≡ suc (pred n)
suc-pred F.zero = refl
suc-pred (F.suc _) = refl

p₀ : ℕ
p₀ = pred q

q≡ : q ≡ suc p₀
q≡ = suc-pred 𝟘

import LinearAlgebra.FiniteFieldResultantNorm
module RN = LinearAlgebra.FiniteFieldResultantNorm TG.isField TG.inverse TG.nontrivial p₀
import LinearAlgebra.FiniteFieldNormCharacter
module NC = LinearAlgebra.FiniteFieldNormCharacter TG.isField TG.inverse TG.nontrivial

-- φ y = y^(q) in the form used by `FiniteFieldResultantNorm`.
φ≡frob : ∀ y → y ^ᴬ suc p₀ ≡ TG.frob y
φ≡frob y = trans (cong (y ^ᴬ_) (sym q≡)) (sym (pow≡^ q y))

-- The monic polynomial π = mapP f.
π : PK.Poly
π = BC.mapP f

-- The coefficients of π.
coeffπ : ℕ → TG.K
coeffπ = PK.coeff π

module _ (char-F : multF p 𝟙 ≡ 𝟘) (d∣n : suc ef ∣ suc eg) (monic-f : PF.coeff f (suc ef) ≡ 𝟙) where

  open Frobenius p r prime card-F char-F using (frob-+)

  frob-add : ∀ a b → TG._+K_ a b ^ᴬ suc p₀ ≡ TG._+K_ (a ^ᴬ suc p₀) (b ^ᴬ suc p₀)
  frob-add a b = trans (φ≡frob _) (trans (frob-+ a b) (cong₂ TG._+K_ (sym (φ≡frob a)) (sym (φ≡frob b))))

  -- Coefficients fixed by φ.
  Fixed : PK.Poly → Set
  Fixed = RN.Fixed frob-add

  -- π is monic of degree d.
  monic-π : MonicOf π (suc ef)
  monic-π = monic-of-degree
    (trans (BC.map-coeff f (suc ef)) (trans (cong TG.embed monic-f) TG.embed-one))
    (λ n lt → trans (BC.map-coeff f n) (trans (cong TG.embed (DF.Degree.above (MF.Irreducible.f-degree I) n lt)) TG.embed-zero))

  -- The conjugates x, φx, …, φ^(d−1) x as a list.
  conjugates-of : TG.K → List TG.K
  conjugates-of x = tabulate {n = suc ef} (λ i → frob^ (F.toℕ i) x)

  frob^-suc : ∀ i x → frob^ (suc i) x ≡ frob^ i (TG.frob x)
  frob^-suc zero x = refl
  frob^-suc (suc i) x = cong TG.frob (frob^-suc i x)

  -- `RN.conj` is the list of conjugates.
  conj-tab : ∀ k x → RN.conj frob-add k x ≡ tabulate {n = k} (λ i → frob^ (F.toℕ i) x)
  conj-tab zero x = refl
  conj-tab (suc k) x = cong (x ∷_) (trans (conj-tab k (x ^ᴬ suc p₀))
    (trans (cong (λ z → tabulate {n = k} (λ i → frob^ (F.toℕ i) z)) (φ≡frob x))
      (tabulate-cong (λ i → sym (frob^-suc (F.toℕ i) x)))))

  module ForRoot (x : TG.K) (rx : IsRoot x) where
    open CD.ForRoot char-F x rx using (conjugates; frob^-inj; per-of-fixed; period-bound)

    L : List TG.K
    L = conjugates-of x

    L-roots : All IsRoot L
    L-roots = tabulate⁺ (λ i → CJ.root-frob^ char-F (F.toℕ i) x rx)

    L-length : length L ≡ suc ef
    L-length = length-tabulate {n = suc ef} (λ i → frob^ (F.toℕ i) x)

    -- If φ^d x = φ^k x with k < d then φ^d x = x.
    period-aux : ∀ k → k < suc ef → frob^ (suc ef) x ≡ frob^ k x → frob^ (suc ef) x ≡ x
    period-aux zero _ h = h
    period-aux (suc k) (s≤s k<ef) h = ⊥-elim (ℕP.1+n≰n (ℕP.≤-trans
      (subst (λ e → suc e ≤ suc o) (sym (proj₂ split)) (period-bound d∣n char-F o (per-of-fixed (suc o) fixed)))
      (ℕP.+-monoˡ-≤ o (s≤s (z≤n {k})))))
      where
      split : ∃ λ o → suc k + o ≡ ef
      split = ℕP.m≤n⇒∃[o]m+o≡n k<ef
      o = proj₁ split
      shift : suc ef ≡ suc k + suc o
      shift = trans (cong suc (sym (proj₂ split))) (sym (ℕP.+-suc (suc k) o))
      fixed : frob^ (suc o) x ≡ x
      fixed = frob^-inj (suc k) (trans (sym (CJ.frob^-plus char-F (suc k) (suc o) x))
        (trans (sym (cong (λ m → frob^ m x) shift)) h))

    period : frob^ (suc ef) x ≡ x
    period = go (∈-tabulate⁻ {n = suc ef} (IR.full-list L conjugates′ L-roots L-length _ (CJ.root-frob^ char-F (suc ef) x rx)))
      where
      conjugates′ = conjugates d∣n char-F
      go : ∃ (λ i → frob^ (suc ef) x ≡ frob^ (F.toℕ i) x) → frob^ (suc ef) x ≡ x
      go (i , h) = period-aux (F.toℕ i) (FP.toℕ<n i) h

    -- π = Π_{i<d} (X − φ^i x).
    π-product : π ≈ₚ linProd L
    π-product = MRF.monic-roots π L (subst (MonicOf π) (sym L-length) monic-π) (conjugates d∣n char-F) L-roots

    -- The hypothesis of `FiniteFieldResultantNorm` holds.
    Vieta : Resultant.monic TG.isField ef coeffπ ≈ₚ linProd (RN.conj frob-add (suc ef) x)
    Vieta = ≈-trans (MRF.monic-tail ef π monic-π)
      (subst (λ l → π ≈ₚ linProd l) (sym (conj-tab (suc ef) x)) π-product)

    x-period : x ^ᴬ (suc p₀ ^ suc ef) ≡ x
    x-period = trans (cong (λ m → x ^ᴬ (m ^ suc ef)) (sym q≡))
      (trans (sym (pow≡^ (q ^ suc ef) x)) (trans (sym (frob^-pow (suc ef) x)) period))


    -- Polynomials over F_q have coefficients fixed by φ.
    fixed-map : ∀ h₀ → Fixed (BC.mapP h₀)
    fixed-map [] = All.[]
    fixed-map (c ∷ h₀) = trans (φ≡frob _) (TG.embed-fixed c) All.∷ fixed-map h₀
