{-# OPTIONS --safe --without-K #-}
-- The resultant hypotheses of `FiniteFieldQuadraticSum.Count`, proved.
--
-- For a monic irreducible π = monicAt (suc e) i of degree d = e + 1 over F = F_q and a root x of π in
-- K = F[X]/(g) = F_{qⁿ}, n = eg + 1, and f ∈ F[X], let RK = embed (Res_F(π, f)).
--   * `norm-res-root`: N_{td}(f x) = RK^t (`FiniteFieldIrreducibleResultantBase.norm-res-base`;
--     a root forces d ∣ n by `FiniteFieldIrreducibleRoots.no-roots`);
--   * `res-embed`: embed (Res_F(π, f)) = RK, by definition.
-- RK equals Res_K(π, f) by `Matrix.ResultantHom.res-hom`. Taking the image of Res_F as the definition keeps
-- determinants over K out of the types.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_)
open import Data.Nat.Divisibility using (_∣_; _∣?_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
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
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import Matrix.Resultant as Resultant
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import Algebra.Polynomial.Base TG.isField as PK
import LinearAlgebra.FiniteFieldNormResultantStatement TG.isField TG.inverse TG.nontrivial as NS

private
  module PerPi (e : ℕ) (i : Fin (suc q₀ ^ suc e)) (I : MF.Irreducible (monicAt (suc e) i) e) where
    π = monicAt (suc e) i

    import LinearAlgebra.FiniteFieldIrreducibleResultantBase isFieldF inverseF 1≢0F π e I g eg J p r prime card-F as RM
    import LinearAlgebra.FiniteFieldIrreducibleRoots isFieldF inverseF 1≢0F π e I g eg J p r prime card-F as IR

    monic-π : PF.coeff π (suc e) ≡ 𝟙
    monic-π = MonicOf.top (monicAt-of (suc e) i)

    d∣n : ∀ x → MP.Root e i x → suc e ∣ suc eg
    d∣n x rt = go (suc e ∣? suc eg)
      where
      go : Dec (suc e ∣ suc eg) → suc e ∣ suc eg
      go (yes d) = d
      go (no ¬d) = ⊥-elim (IR.no-roots char-F ¬d x rt)

    nrr : ∀ x → MP.Root e i x → NS.NormRes q₀ e (PK.eval (BC.mapP f) x) (TG.embed (Resultant.res isFieldF e (PF.coeff π) f))
    nrr x rt = RM.ForRoot.norm-res-base char-F (d∣n x rt) monic-π x rt f

-- The image of Res_F(π, f) in K.
RK : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → TG.K
RK e i I = TG.embed (Resultant.res isFieldF e (PF.coeff (monicAt (suc e) i)) f)

norm-res-root : ∀ e i x (I : MF.Irreducible (monicAt (suc e) i) e) → MP.Root e i x →
  NS.NormRes q₀ e (PK.eval (BC.mapP f) x) (RK e i I)
norm-res-root e i x I rt = PerPi.nrr e i I x rt

res-embed : ∀ e i (I : MF.Irreducible (monicAt (suc e) i) e) →
  TG.embed (Resultant.res isFieldF e (PF.coeff (monicAt (suc e) i)) f) ≡ RK e i I
res-embed e i I = refl
