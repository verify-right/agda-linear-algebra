{-# OPTIONS --safe --without-K #-}
-- The quadratic character sum Σ_{x ∈ K} χ_K(f x) over K = F_{qʳ} as a sum over irreducibles of F_q[X].
--
-- Setting: F = F_q with q = q₀ + 1 odd, K = F[X]/(g) = F_{qʳ}, r = eg + 1, f ∈ F[X], and
-- χ_F, χ_K the quadratic characters (`LinearAlgebra.FiniteFieldQuadraticCharacter`).
-- For a monic irreducible π of degree d put ρ(π) = Res(π, f) = det f(C_π) ∈ F, the norm of f in F[X]/(π),
-- and w(π) = χ_F(ρ(π)).
--   * `root-character`: if d ∣ r and x ∈ K is a root of π, then χ_K(f(x)) = w(π)^(r/d).
--     Proof: N_r(f x) = ρ(π)^(r/d) (`FiniteFieldResultantNorm.norm-res`), so χ_K(f x) = χ_F(ρ(π)^(r/d))
--     (`FiniteFieldExtensionCharacter.χ-norm`) = χ_F(ρ(π))^(r/d) (`χ-mul`).
--   * `character-sum`: Σ_{x∈K} χ_K(f x) = Σ_{deg π ∣ r} deg π · w(π)^(r/deg π) (= `Sdiv r` of
--     `Algebra.Polynomial.MonicWeightedSum`). Proof: partition K by minimal polynomial
--     (`FiniteFieldMinimalPolynomialPartition.sum-by-minimal-polynomial`); the roots of π are d in number when
--     d ∣ r and none otherwise.
--   * `Count.affine-count≡`: #{(x,y) ∈ K² : y² = f x} = qʳ + Sdiv r, from the fibres of squaring
--     (`FiniteFieldQuadraticCharacter.fibre`). With the point at infinity, N_r = qʳ + 1 + Sdiv r.
-- Hypotheses not proved here (module `Conjugates`), for each monic irreducible π with a root x in K:
--   (norm-res-root)  N_{K/F}(f x) = Res_K(π, f)^(r/d), the conclusion of `FiniteFieldResultantNorm.norm-res`,
--                    which follows from Vieta, π = Π_{i<d}(X − x^(qⁱ)), and x^(q^d) = x;
--   (res-embed)      the embedding F → K carries Res_F(π, f) to Res_K(π, f).
-- The weight w is a parameter with w(π) = χ_F(Res(π, f)) (`w-res`).
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14, Theorem 2.23;
--   S. Kopparty, The Weil bounds, §4.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides)
open import Data.Nat.DivMod using (_/_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Solver as ℤS
module ℤSolver = ℤS.+-*-Solver
import LinearAlgebra.UniqueListCount as LC
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; length; _∷_; [])
import Data.List.Relation.Unary.All as All
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
import Data.Nat.Properties as ℕP
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)

module LinearAlgebra.FiniteFieldQuadraticSum {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : suc q₀ ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  (f : List (Fin (suc q₀)))
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ q₀) (neg-F : (⊖ 𝟙) ≢ 𝟙)
  (H : ℕ) (H>0 : 0 ℕ.< H) (odd-K : H + H + 1 ≡ suc q₀ ^ suc eg)
  where

private
  q = suc q₀

module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
open TowerExtension isFieldF inverseF 1≢0F g eg J using (extension)
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import LinearAlgebra.FiniteFieldMinimalPolynomialPartition isFieldF inverseF 1≢0F g eg J p r prime card-F as MP
import LinearAlgebra.FiniteFieldUnitsFin {suc q₀} isFieldF inverseF 1≢0F as UF
import LinearAlgebra.FiniteFieldUnitsFin {suc q₀ ^ suc eg} TG.isField TG.inverse TG.nontrivial as UK
import LinearAlgebra.FiniteFieldExtensionCharacter extension as EC
import LinearAlgebra.FiniteFieldQuadraticCharacter isFieldF FinP._≟_ inverseF 1≢0F as QF
import LinearAlgebra.FiniteFieldQuadraticCharacter TG.isField FinP._≟_ TG.inverse TG.nontrivial as QK

------------------------------------------------------------------------
-- The two characters.

private
  len-F : length UF.units ≡ h + h
  len-F = UF.length-units-odd {h} (cong suc (sym odd-F))

  odd-K′ : suc q₀ ^ suc eg ≡ suc (H + H)
  odd-K′ = trans (sym odd-K) (ℕP.+-comm (H + H) 1)

  len-K : length UK.units ≡ H + H
  len-K = UK.length-units-odd {H} odd-K′

  neg-K : (TG.-K TG.1K) ≢ TG.1K
  neg-K e = neg-F (TG.embed-injective (trans (BC.embed-neg 𝟙)
    (trans (cong TG.-K_ TG.embed-one) (trans e (sym TG.embed-one)))))

χF : Fin q → ℤ
χF = EC.χF UF.unitList h h>0 len-F neg-F odd-F UK.unitList H H>0 len-K neg-K odd-K

χK : TG.K → ℤ
χK = EC.χK UF.unitList h h>0 len-F neg-F odd-F UK.unitList H H>0 len-K neg-K odd-K

------------------------------------------------------------------------
-- Powers and the characters.

private
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })
  module KR = CommutativeRing (record { isCommutativeRing = TG.isField })

open import Algebra.Properties.CommutativeSemiring.Exp FR.commutativeSemiring using () renaming (_^_ to _^F_)
open import Algebra.Properties.CommutativeSemiring.Exp KR.commutativeSemiring using () renaming (_^_ to _^K_)

-- Powers in ℤ: zpow x t = x^t.
zpow : ℤ → ℕ → ℤ
zpow x zero = ℤ.+ 1
zpow x (suc t) = x ℤ.* zpow x t

one-^F : ∀ n → 𝟙 ^F n ≡ 𝟙
one-^F zero = refl
one-^F (suc n) = trans (FR.*-identityˡ (𝟙 ^F n)) (one-^F n)

χF-one : χF 𝟙 ≡ ℤ.+ 1
χF-one = QF.χ-square UF.unitList h h>0 len-F neg-F 1≢0F (one-^F h)

χF-mul : ∀ a b → χF (a ⊗ b) ≡ χF a ℤ.* χF b
χF-mul = QF.χ-mul UF.unitList h h>0 len-F neg-F

-- χ(a^t) = χ(a)^t.
χF-pow : ∀ t a → χF (a ^F t) ≡ zpow (χF a) t
χF-pow zero a = χF-one
χF-pow (suc t) a = trans (χF-mul a (a ^F t)) (cong (χF a ℤ.*_) (χF-pow t a))

-- The embedding F → K commutes with powers.
embed-^ : ∀ t a → TG.embed (a ^F t) ≡ TG.embed a ^K t
embed-^ zero a = TG.embed-one
embed-^ (suc t) a = trans (TG.embed-mul a (a ^F t)) (cong (TG.embed a TG.*K_) (embed-^ t a))

------------------------------------------------------------------------
-- The norm of f(x) through the resultant.

import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.Base TG.isField as PK
import Algebra.Polynomial.MonogenicField isFieldF FinP._≟_ inverseF as MF
import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt)
open import Algebra.Polynomial.MonicMultiples isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using () renaming (ind to indPA)
open import Algebra.Polynomial.MonicIrreducible isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (irrInd-irr)
open import Algebra.Polynomial.MonicDivisorSum isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (irrI)
open import Algebra.Polynomial.MonicCount isFieldF FinP._≟_ inverseF using (MonicOf)
open import Algebra.Polynomial.MonicWeightedSum isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (module Weighted)
open import LinearAlgebra.FiniteSumPartition using (module Partition) renaming (ind to indFS; ind-yes to indFS-yes; ind-no to indFS-no)
import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid as SN
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS
open import Algebra.Properties.Monoid.Mult ℤP.+-0-monoid using (_×_; ×-homo-0)
open import Algebra.FinSumSupport ℤP.+-0-monoid using (sum-zeros)
import Data.Nat.DivMod as ℕDM
open import Algebra.Polynomial.MonicGauss isFieldF FinP._≟_ inverseF 1≢0F {q = q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (irrI-01)
open PK using (_≈ₚ_)
import Matrix.Resultant as Resultant
open import Matrix.ResultantRoot TG.isField using (linProd)
import LinearAlgebra.FiniteFieldResultantNorm TG.isField TG.inverse TG.nontrivial q₀ as RN
open import LinearAlgebra.FiniteFieldNormCharacter TG.isField TG.inverse TG.nontrivial using (norm)
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)
open Powers TG.isField using (pow≡^)
open TowerExtension isFieldF inverseF 1≢0F g eg J using (module Frobenius)
open MP using (Root; root?; weight)

-- The resultant Res(π, f) = det f(C_π) ∈ F of the monic polynomial with index i and degree e + 1.
ResF : ∀ e → Fin (q ^ suc e) → Fin q
ResF e i = Resultant.res isFieldF e (PF.coeff (monicAt (suc e) i)) f

private
  -- φ y = y^q is the Frobenius of the tower.
  φ≡frob : ∀ y → y ^K q ≡ TG.frob y
  φ≡frob y = sym (pow≡^ q y)

  frob-add : ∀ a b → (a TG.+K b) ^K q ≡ (a ^K q) TG.+K (b ^K q)
  frob-add a b = trans (φ≡frob _) (trans (FB.frob-+ a b) (cong₂ TG._+K_ (sym (φ≡frob a)) (sym (φ≡frob b))))
    where module FB = Frobenius p r prime card-F char-F

  -- Images of polynomials of F[X] have coefficients fixed by φ.
  fixed-map : ∀ h₀ → RN.Fixed frob-add (BC.mapP h₀)
  fixed-map [] = All.[]
  fixed-map (c ∷ h₀) = trans (φ≡frob _) (TG.embed-fixed c) All.∷ fixed-map h₀

-- Residual hypotheses, for a monic irreducible π = monicAt (suc e) i with a root x.
-- norm-res is the conclusion of RN.norm-res, which follows from Vieta (Res_K(π) = ∏ (X - x^(q^j)))
-- and the period x^(q^(e+1)) = x; applying RN.norm-res inside this module exceeded 6 GB.
private
  ×≡ : ∀ {m n : ℕ} {a b : ℤ} → m ≡ n → a ≡ b → m × a ≡ n × b
  ×≡ refl refl = refl

  ×≡ˡ : ∀ {m n : ℕ} {a : ℤ} → m ≡ n → m × a ≡ n × a
  ×≡ˡ refl = refl

  ×≡ʳ : ∀ {m : ℕ} {a b : ℤ} → a ≡ b → m × a ≡ m × b
  ×≡ʳ refl = refl

  ×-0 : ∀ n → n × (ℤ.+ 0) ≡ ℤ.+ 0
  ×-0 zero = refl
  ×-0 (suc n) = trans (ℤP.+-identityˡ _) (×-0 n)

  indPA-yes′ : ∀ {Q : Set} (d : Dec Q) → Q → indPA d ≡ 1
  indPA-yes′ (yes _) _ = refl
  indPA-yes′ (no ¬q) q = ⊥-elim (¬q q)

  indPA-no′ : ∀ {Q : Set} (d : Dec Q) → ¬ Q → indPA d ≡ 0
  indPA-no′ (yes q) ¬q = ⊥-elim (¬q q)
  indPA-no′ (no _) _ = refl

module Conjugates
  (norm-res-root : ∀ e i x → MF.Irreducible (monicAt (suc e) i) e → Root e i x → ∀ t →
    norm q₀ (t * suc e) (PK.eval (BC.mapP f) x) ≡
      Resultant.res TG.isField e (PK.coeff (BC.mapP (monicAt (suc e) i))) (BC.mapP f) ^K t)
  (res-embed : ∀ e i → MF.Irreducible (monicAt (suc e) i) e →
    TG.embed (ResF e i) ≡ Resultant.res TG.isField e (PK.coeff (BC.mapP (monicAt (suc e) i))) (BC.mapP f))
  where

  -- χ_K(f x) = χ_F(Res(π, f))^t for a root x of π when r = t·d.
  root-character : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → ∀ x → Root e i x → ∀ t → suc eg ≡ t * suc e →
    χK (PK.eval (BC.mapP f) x) ≡ zpow (χF (ResF e i)) t
  root-character e i I x rt t eq = trans (EC.χ-norm UF.unitList h h>0 len-F neg-F odd-F UK.unitList H H>0 len-K neg-K odd-K
      (PK.eval (BC.mapP f) x) (ResF e i ^F t) ea) (χF-pow t (ResF e i))
    where
    ea : TG.embed (ResF e i ^F t) ≡ norm q₀ (suc eg) (PK.eval (BC.mapP f) x)
    ea = trans (embed-^ t (ResF e i)) (trans (cong (_^K t) (res-embed e i I))
      (trans (sym (norm-res-root e i x I rt t)) (cong (λ n → norm q₀ n (PK.eval (BC.mapP f) x)) (sym eq))))


  ----------------------------------------------------------------------
  -- The sum over K, for a multiplicative weight w with w(π) = χ_F(Res(π, f)).

  module Assembly (w : PF.Poly → ℤ)
    (w-cong : ∀ {a b} → a PF.≈ₚ b → w a ≡ w b)
    (w-one : w (PF.const 𝟙) ≡ ℤ.+ 1)
    (w-* : ∀ {a b k m} → MonicOf a k → MonicOf b m → w (a PF.*ₚ b) ≡ w a ℤ.* w b)
    (w-res : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → w (monicAt (suc e) i) ≡ χF (ResF e i))
    where

    open Weighted ℤP.+-*-commutativeRing w w-cong w-one w-* using (Sdiv; pw)
    module PM = Partition ℤP.+-0-commutativeMonoid

    pw-zpow : ∀ x t → pw x t ≡ zpow x t
    pw-zpow x zero = refl
    pw-zpow x (suc t) = cong (x ℤ.*_) (pw-zpow x t)

    φ : TG.K → ℤ
    φ x = χK (PK.eval (BC.mapP f) x)

    module PerPi (e : ℕ) (i : Fin (q ^ suc e)) where
      π = monicAt (suc e) i

      -- The summand of the partition.
      term : ℤ
      term = PM.∑ (λ x → weight e i x PM.• φ x)

      -- The summand of `Sdiv`.
      rhs : ℤ
      rhs = (irrI e i * suc e) × (indPA (suc e ∣? suc eg) × pw (w π) (suc eg / suc e))

      zero-case : irrI e i ≡ 0 → term ≡ rhs
      zero-case z = trans (sum-zeros (λ x → weight e i x PM.• φ x) (λ x → ×≡ (wz x) refl))
        (sym (×≡ (cong (_* suc e) z) refl))
        where wz : ∀ x → weight e i x ≡ 0
              wz x = cong (_* indFS (root? e i x)) z

      one-case : irrI e i ≡ 1 → term ≡ rhs
      one-case o = go (suc e ∣? suc eg)
        where
        I : MF.Irreducible π e
        I = irrInd-irr e i o

        wt : ∀ x → weight e i x ≡ indFS (root? e i x)
        wt x = trans (cong (_* indFS (root? e i x)) o) (ℕP.*-identityˡ _)

        coef : irrI e i * suc e ≡ suc e
        coef = trans (cong (_* suc e) o) (ℕP.*-identityˡ _)

        go : Dec (suc e ∣ suc eg) → term ≡ rhs
        go (yes (divides t eq)) = trans by-weights (sym rhs≡)
          where
          c : ℤ
          c = pw (w π) (suc eg / suc e)
          ct : suc eg / suc e ≡ t
          ct = subst (λ n → n / suc e ≡ t) (sym eq) (ℕDM.m*n/n≡m t (suc e))
          d1 : indPA (suc e ∣? suc eg) ≡ 1
          d1 = indPA-yes′ (suc e ∣? suc eg) (divides t eq)
          φ≡c : ∀ x → Root e i x → φ x ≡ c
          φ≡c x rt = trans (root-character e i I x rt t eq)
            (sym (trans (cong (pw (w π)) ct) (trans (pw-zpow (w π) t) (cong (λ z → zpow z t) (w-res e i I)))))
          rhs≡ : rhs ≡ suc e PM.• c
          rhs≡ = trans (×≡ˡ {a = indPA (suc e ∣? suc eg) × c} coef)
            (×≡ʳ {m = suc e} (trans (×≡ˡ {a = c} d1) (PM.×-homo-1 c)))
          pointwise : ∀ x → weight e i x PM.• φ x ≡ indFS (root? e i x) PM.• c
          pointwise x = trans (×≡ˡ {a = φ x} (wt x)) (by (root? e i x))
            where by : (d : Dec (Root e i x)) → indFS d PM.• φ x ≡ indFS d PM.• c
                  by (yes rt) = ×≡ʳ {m = indFS (yes rt)} (φ≡c x rt)
                  by (no _) = refl
          by-weights : term ≡ suc e PM.• c
          by-weights = trans (MS.sum-cong-≗ pointwise)
            (trans (sym (PM.sum-• (λ x → indFS (root? e i x)) c))
              (×≡ˡ {a = c} (MP.PerPi.count-yes char-F e i I (divides t eq))))
        go (no ¬d) = trans (sum-zeros (λ x → weight e i x PM.• φ x) (λ x → ×≡ˡ {a = φ x} (trans (wt x) (indFS-no (root? e i x) (IR.no-roots char-F ¬d x)))))
          (sym (trans (×≡ʳ {m = irrI e i * suc e} (×≡ˡ {a = pw (w π) (suc eg / suc e)} (indPA-no′ (suc e ∣? suc eg) ¬d))) (×-0 (irrI e i * suc e))))
          where import LinearAlgebra.FiniteFieldIrreducibleRoots isFieldF inverseF 1≢0F π e I g eg J p r prime card-F as IR

      term≡rhs : term ≡ rhs
      term≡rhs = [ zero-case , one-case ]′ (irrI-01 e i)

    -- Σ_{x ∈ K} χ_K(f x) = Σ_{deg π ∣ r} deg π · w(π)^(r/deg π).
    character-sum : MS.sum φ ≡ Sdiv (suc eg)
    character-sum = trans (MP.sum-by-minimal-polynomial char-F ℤP.+-0-commutativeMonoid φ) (MS.sum-cong-≗ per-degree)
      where
      per-degree : ∀ (e : Fin (suc eg)) → MS.sum (λ (i : Fin (q ^ suc (toℕ e))) → PerPi.term (toℕ e) i) ≡ MS.sum (λ (i : Fin (q ^ suc (toℕ e))) → PerPi.rhs (toℕ e) i)
      per-degree e = MS.sum-cong-≗ (PerPi.term≡rhs (toℕ e))

------------------------------------------------------------------------
-- Point count of y² = f(x) over K.

private
  sum-+ℤ : ∀ {n} (a b : Fin n → ℤ) → MS.sum (λ x → a x ℤ.+ b x) ≡ MS.sum a ℤ.+ MS.sum b
  sum-+ℤ {zero} a b = refl
  sum-+ℤ {suc n} a b = trans (cong (λ z → (a Fin.zero ℤ.+ b Fin.zero) ℤ.+ z) (sum-+ℤ (λ x → a (Fin.suc x)) (λ x → b (Fin.suc x))))
    (solve 4 (λ a₀ b₀ sa sb → (a₀ :+ b₀) :+ (sa :+ sb) := (a₀ :+ sa) :+ (b₀ :+ sb)) refl
      (a Fin.zero) (b Fin.zero) (MS.sum (λ x → a (Fin.suc x))) (MS.sum (λ x → b (Fin.suc x))))
    where open ℤSolver using (solve; _:+_; _:=_)

  sum-one : ∀ n → MS.sum {n} (λ _ → ℤ.+ 1) ≡ ℤ.+ n
  sum-one zero = refl
  sum-one (suc n) = trans (cong (λ z → ℤ.+ 1 ℤ.+ z) (sum-one n)) refl

-- The affine points (x, y) ∈ K × K with y² = f(x), counted by the fibres of squaring over the
-- elements x ∈ K.
affine-count : ℤ
affine-count = MS.sum (λ x → ℤ.+ LC.count (λ y → (y TG.*K y) FinP.≟ PK.eval (BC.mapP f) x) (TG.0K ∷ UK.units))

-- #{(x, y) ∈ K² : y² = f(x)} = |K| + Σ_{x∈K} χ_K(f x)  (all y ∈ K lie in 𝟘 ∷ units).
affine-count-χ : affine-count ≡ ℤ.+ (suc q₀ ^ suc eg) ℤ.+ MS.sum (λ x → χK (PK.eval (BC.mapP f) x))
affine-count-χ = trans (MS.sum-cong-≗ (λ x → QK.fibre UK.unitList H H>0 len-K neg-K (PK.eval (BC.mapP f) x)))
  (trans (sum-+ℤ (λ _ → ℤ.+ 1) (λ x → χK (PK.eval (BC.mapP f) x)))
    (cong (λ z → z ℤ.+ MS.sum (λ x → χK (PK.eval (BC.mapP f) x))) (sum-one (suc q₀ ^ suc eg))))

-- Point count: the affine count of y² = f(x) over K is q^r + Sdiv r (N_r = affine count + 1 point at infinity,
-- so Sdiv r = N_r − q^r − 1).
module Count (w : PF.Poly → ℤ)
  (norm-res-root : ∀ e i x → MF.Irreducible (monicAt (suc e) i) e → Root e i x → ∀ t →
    norm q₀ (t * suc e) (PK.eval (BC.mapP f) x) ≡
      Resultant.res TG.isField e (PK.coeff (BC.mapP (monicAt (suc e) i))) (BC.mapP f) ^K t)
  (res-embed : ∀ e i → MF.Irreducible (monicAt (suc e) i) e →
    TG.embed (ResF e i) ≡ Resultant.res TG.isField e (PK.coeff (BC.mapP (monicAt (suc e) i))) (BC.mapP f))
  (w-cong : ∀ {a b} → a PF.≈ₚ b → w a ≡ w b)
  (w-one : w (PF.const 𝟙) ≡ ℤ.+ 1)
  (w-* : ∀ {a b k m} → MonicOf a k → MonicOf b m → w (a PF.*ₚ b) ≡ w a ℤ.* w b)
  (w-res : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → w (monicAt (suc e) i) ≡ χF (ResF e i))
  where
  open Conjugates norm-res-root res-embed
  open Assembly w w-cong w-one w-* w-res using (character-sum)
  open Weighted ℤP.+-*-commutativeRing w w-cong w-one w-* using (Sdiv)

  affine-count≡ : affine-count ≡ ℤ.+ (suc q₀ ^ suc eg) ℤ.+ Sdiv (suc eg)
  affine-count≡ = trans affine-count-χ (cong (λ z → ℤ.+ (suc q₀ ^ suc eg) ℤ.+ z) character-sum)
