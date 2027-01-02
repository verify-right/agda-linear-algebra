{-# OPTIONS --safe --without-K #-}
-- Res(f₀, P) = (−1)^(d·(e+1)) Res(P, f₀) over F_q, for P monic irreducible of degree e + 1 with e + 1 ∣ n.
--
-- Setting: F = F_q, K = F[X]/(g) = F_{qⁿ} with n = eg + 1, f₀ = monic m₀ g₀ monic of degree d = m₀ + 1 over F.
-- Over K the polynomial P has a root x (`FiniteFieldIrreducibleRoots.roots-exactly`) and is the product
-- of the conjugates X − φⁱx (`FiniteFieldIrreducibleVieta`), so
-- `Matrix.ResultantSymmetryFactors.res-symmetry-factors` gives the identity in K; `FiniteFieldResultantSymmetryCore`
-- transfers it to F along the embedding F → K, which commutes with resultants (`FiniteFieldResultantEmbed`)
-- and is injective.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §8 (resultant).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _*_; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
open import Data.List.Base using (List; _∷_; []; length)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)
import Algebra.Polynomial.Base as PolyBase

module LinearAlgebra.FiniteFieldResultantSymmetry {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  (m₀ : ℕ) (g₀ : ℕ → Fin q)
  (e : ℕ) (P : List (Fin q)) (I : FFT.Irreducible isFieldF inverseF 1≢0F P e)
  (d∣n : suc e ∣ suc eg) (monic-P : PolyBase.coeff isFieldF P (suc e) ≡ 𝟙)
  where

import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.Base (FFT.Tower.isField isFieldF inverseF 1≢0F g eg J) as PK
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import LinearAlgebra.FiniteFieldIrreducibleVieta isFieldF inverseF 1≢0F P e I g eg J p r prime card-F as V
import LinearAlgebra.FiniteFieldIrreducibleRoots isFieldF inverseF 1≢0F P e I g eg J p r prime card-F as IR
import LinearAlgebra.FiniteFieldResultantEmbed isFieldF inverseF 1≢0F g eg J as E
import LinearAlgebra.FiniteFieldResultantSymmetryCore isFieldF TG.isField TG.embed TG.embed-mul TG.embed-one BC.embed-neg TG.embed-injective as Core
import Matrix.Resultant as Resultant
import Matrix.ResultantBridge as Bridge
import Matrix.ResultantSymmetryFactors as Sym
open import Algebra.Polynomial.MonicCount TG.isField FinP._≟_ TG.inverse using (MonicOf)

-- The monic polynomial f₀ over F.
f₀ : List (Fin q)
f₀ = Resultant.monic isFieldF m₀ g₀

private
  gK₀ : ℕ → TG.K
  gK₀ k = TG.embed (g₀ k)

  -- a root of P in K: the head of the nonempty list of roots
  head-root : ∀ (L : List TG.K) → All.All V.IsRoot L → length L ≡ suc e → Σ TG.K (λ x → V.IsRoot x)
  head-root [] _ ()
  head-root (y ∷ _) (ry All.∷ _) _ = y , ry

  roots = IR.roots-exactly char-F d∣n

  root : Σ TG.K (λ x → V.IsRoot x)
  root = head-root (proj₁ roots) (proj₁ (proj₂ (proj₂ roots))) (proj₂ (proj₂ (proj₂ (proj₂ roots))))

  module SF = Sym isFieldF
  module SK = Sym TG.isField

  -- mapP f₀ is the monic polynomial over K with the embedded coefficients.
  mapf₀ : Resultant.monic TG.isField m₀ gK₀ PK.≈ₚ BC.mapP f₀
  mapf₀ = SK.monic-≈ agree top above
    where
    agree : ∀ i → i ℕ.≤ m₀ → gK₀ i ≡ PK.coeff (BC.mapP f₀) i
    agree i le = trans (cong TG.embed (sym (SF.coeff-monic-below m₀ g₀ i le))) (sym (BC.map-coeff f₀ i))
    top : PK.coeff (BC.mapP f₀) (suc m₀) ≡ TG.1K
    top = trans (BC.map-coeff f₀ (suc m₀)) (trans (cong TG.embed (SF.coeff-monic-top m₀ g₀)) TG.embed-one)
    above : ∀ k → suc m₀ ℕ.< k → PK.coeff (BC.mapP f₀) k ≡ TG.0K
    above k lt = trans (BC.map-coeff f₀ k) (trans (cong TG.embed (SF.coeff-monic-above m₀ g₀ k lt)) TG.embed-zero)

  x : TG.K
  x = proj₁ root
  rx = proj₂ root

  vm : MonicOf (BC.mapP P) (suc e)
  vm = V.monic-π char-F d∣n monic-P

  -- P is the monic polynomial with coefficients coeffπ over K.
  monicπ : Resultant.monic TG.isField e V.coeffπ PK.≈ₚ BC.mapP P
  monicπ = SK.monic-≈ (λ i _ → refl) (MonicOf.top vm) (MonicOf.above vm)

  step1 = E.embed-res-gen m₀ g₀ P
res-symmetry : _
res-symmetry = Core.res-symmetry-core m₀ e g₀ (PF.coeff P) (λ k → TG.embed (PF.coeff P k)) V.coeffπ P f₀ (BC.mapP P) (BC.mapP f₀)
  (proj₂ (V.RN.conj-split (V.frob-add char-F d∣n monic-P) e x))
  (V.ForRoot.Vieta char-F d∣n monic-P x rx)
  step1 (PK.≈-sym monicπ) (λ i _ → sym (BC.map-coeff P i)) mapf₀ (E.embed-res-gen e (PF.coeff P) f₀)
