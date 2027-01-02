{-# OPTIONS --safe --without-K #-}
-- The resultant hypotheses of `FiniteFieldQuadraticSum.Count`, proved.
--
-- For a monic irreducible π = monicAt (suc e) i of degree d = e + 1 over F = F_q and a root x of π in
-- K = F[X]/(g) = F_{qⁿ}, n = eg + 1, and f ∈ F[X]:
--   * `norm-res-root`: N_{tn′}(f x) = Res_K(π, f)^t, n′ = d (`FiniteFieldIrreducibleResultantMap.norm-res-map`;
--     a root forces d ∣ n by `FiniteFieldIrreducibleRoots.no-roots`);
--   * `res-embed`: the embedding F → K carries Res_F(π, f) to Res_K(π, f) (`FiniteFieldResultantEmbed.embed-res`).
-- Kept in a module of its own: the types are inferred, and restating them exceeds 4 GB.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _*_; _^_)
open import Data.Nat.Divisibility using (_∣_; _∣?_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)

module LinearAlgebra.FiniteFieldQuadraticSumRoots {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : suc q₀ ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  (f : List (Fin (suc q₀)))
  where

import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.MonogenicField isFieldF FinP._≟_ inverseF as MF
import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt)
open import Algebra.Polynomial.MonicMultiples isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monicAt-of)
open import Algebra.Polynomial.MonicCount isFieldF FinP._≟_ inverseF using (MonicOf)
import LinearAlgebra.FiniteFieldMinimalPolynomialPartition isFieldF inverseF 1≢0F g eg J p r prime card-F as MP
import LinearAlgebra.FiniteFieldResultantEmbed isFieldF inverseF 1≢0F g eg J as E
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import Matrix.Resultant as Resultant
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import Algebra.Polynomial.Base TG.isField as PK
import Matrix.ResultantFactors TG.isField as RFC

private
  module PerPi (e : ℕ) (i : Fin (suc q₀ ^ suc e)) (I : MF.Irreducible (monicAt (suc e) i) e) where
    π = monicAt (suc e) i

    import LinearAlgebra.FiniteFieldIrreducibleResultantMap isFieldF inverseF 1≢0F π e I g eg J p r prime card-F as RM
    import LinearAlgebra.FiniteFieldIrreducibleRoots isFieldF inverseF 1≢0F π e I g eg J p r prime card-F as IR

    monic-π : PF.coeff π (suc e) ≡ 𝟙
    monic-π = MonicOf.top (monicAt-of (suc e) i)

    d∣n : ∀ x → MP.Root e i x → suc e ∣ suc eg
    d∣n x rt = go (suc e ∣? suc eg)
      where
      go : Dec (suc e ∣ suc eg) → suc e ∣ suc eg
      go (yes d) = d
      go (no ¬d) = ⊥-elim (IR.no-roots char-F ¬d x rt)

    import LinearAlgebra.FiniteFieldIrreducibleVieta isFieldF inverseF 1≢0F π e I g eg J p r prime card-F as V

    -- Res_K(π, f) with the coefficients V.coeffπ = PK.coeff (mapP π), the form produced by `norm-res-map`.
    cπ : ℕ → TG.K
    cπ = V.coeffπ

    RKπ : TG.K
    RKπ = Resultant.res TG.isField e cπ (BC.mapP f)

    nrr : _
    nrr = λ x rt → RM.ForRoot.norm-res-map char-F (d∣n x rt) monic-π x rt f

RK : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → TG.K
RK e i I = PerPi.RKπ e i I

norm-res-root : _
norm-res-root = λ e i x I rt → PerPi.nrr e i I x rt

-- embed (Res_F(π, f)) = Res_K(π, f): `embed-res-gen` (coefficients embed ∘ coeff π) followed by
-- `res-coeff-cong`, which avoids comparing `PK.coeff (mapP π)` with `embed ∘ coeff π` inside the tower ring.
res-embed : ∀ e i (I : MF.Irreducible (monicAt (suc e) i) e) →
  TG.embed (Resultant.res isFieldF e (PF.coeff (monicAt (suc e) i)) f) ≡ RK e i I
res-embed e i I = trans (E.embed-res-gen e (PF.coeff (monicAt (suc e) i)) f)
  (RFC.res-coeff-cong e {λ k → TG.embed (PF.coeff (monicAt (suc e) i) k)} {PerPi.cπ e i I}
    (λ k _ → sym (BC.map-coeff (monicAt (suc e) i) k)) (BC.mapP f))
