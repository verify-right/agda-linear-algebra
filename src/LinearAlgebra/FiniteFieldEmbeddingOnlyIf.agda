{-# OPTIONS --safe --without-K #-}
-- Only if: an F_q-embedding K_f → K_g forces suc ef ∣ suc eg, where K_f = F_q[X]/(f) has
-- q^(suc ef) elements and K_g = F_q[X]/(g) has q^(suc eg) elements.
--
-- Let Ψ : K_f → K_g be an injective F_q-algebra homomorphism (`FiniteFieldEmbedding.IsFieldEmb`).
-- Write d = suc ef and n = suc eg.
--   * Every element y = Ψ x satisfies y^(q^d) = y, since x^(q^d) = x in K_f (`frob-period`)
--     and Ψ commutes with powers (`Ψ-pow`).
--   * Every element satisfies y^(q^n) = y in K_g (`frobenius-qⁿ`).
--   * Let Per k mean y^(q^k) = y for all y in the image of Ψ. Per is closed under subtraction
--     (`P-sub`; cancellation of x ↦ x^(q^a) on K_g, `cancel`). Euclid's algorithm
--     (`LinearAlgebra.PeriodEuclid`) gives k with Per k, k ∣ d and k ∣ n.
--   * The image of Ψ lies in the subfield of K_g of elements fixed by x ↦ x^(q^k). That subfield
--     has q^k elements when k ∣ n (`FiniteFieldSubfieldSizeTower.subfield-card`). Ψ is injective
--     on the q^d elements of K_f, so q^d ≤ q^k (`LinearAlgebra.DistinctListLength.length≤`).
--   * Hence d ≤ k. Since k ∣ d, k = d, and k ∣ n gives d ∣ n.
-- The field F_q is given by its characteristic data (p-prime p, q = p^r, multF p 𝟙 ≡ 𝟘), as
-- in `FiniteFieldSubfieldSizeTower`.
-- References: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.6
--   (the subfield of F_{q^n} of order q^d exists iff d ∣ n) and Theorem 2.3 (a field of order q^n
--   contains a subfield of order q^d iff d ∣ n).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _^_; _*_; _<_; s≤s; z≤n; _∸_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.List.Base using (List; map; length; tabulate; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺)
open import Data.List.Properties using (length-map; length-tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
import LinearAlgebra.FiniteFieldTower as FFT
import LinearAlgebra.DistinctListLength as DL
import LinearAlgebra.PeriodEuclid

module LinearAlgebra.FiniteFieldEmbeddingOnlyIf {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  where

import LinearAlgebra.FiniteFieldEmbedding isFieldF inverseF 1≢0F f ef I g eg J as FE
import LinearAlgebra.FiniteFieldRootInExtension isFieldF inverseF 1≢0F f ef I g eg J as RIE
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F g eg J using (frob^; Subfield; frob^-pow)
import LinearAlgebra.FiniteFieldSubfieldSizeTower isFieldF inverseF 1≢0F g eg J as SST
open import Data.Product.Base using (proj₁; proj₂; _×_)
open import Data.Nat.Base using (_∸_)
import Data.Nat.Properties as ℕP
module TF = FFT.Tower isFieldF inverseF 1≢0F f ef I
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
open TowerExtension g eg J using (multF)

------------------------------------------------------------------------
-- Power laws for an embedding and cancellation of x ↦ x^(q^a) on K_g.

length-allFin : ∀ n → length (allFin n) ≡ n
length-allFin n = length-tabulate {n = n} (λ i → i)

module Only (Ψ : TF.K → TG.K) (E : FE.IsFieldEmb Ψ) where

  Ψ-pow : ∀ k x → Ψ (TF.pow k x) ≡ TG.pow k (Ψ x)
  Ψ-pow zero x = FE.IsFieldEmb.1-hom E
  Ψ-pow (suc k) x = trans (FE.IsFieldEmb.*-hom E x (TF.pow k x)) (cong (TG._*K_ (Ψ x)) (Ψ-pow k x))

  -- x^(q^(a·eg)) undoes x ↦ x^(q^a), since q^a · q^(a·eg) = q^((suc eg)·a) and x^(q^(suc eg)) = x.
  back : ∀ a z → TG.pow (q ^ (a * eg)) (TG.pow (q ^ a) z) ≡ z
  back a z = trans (TG.pow-pow (q ^ a) (q ^ (a * eg)) z)
    (trans (cong (λ m → TG.pow m z) step)
      (TG.frob-period a z))
    where
    step : q ^ a * q ^ (a * eg) ≡ q ^ (suc eg * a)
    step = trans (sym (ℕP.^-distribˡ-+-* q a (a * eg)))
      (cong (q ^_) (cong (a +_) (ℕP.*-comm a eg)))

  cancel : ∀ a z w → TG.pow (q ^ a) z ≡ TG.pow (q ^ a) w → z ≡ w
  cancel a z w h = trans (sym (back a z)) (trans (cong (TG.pow (q ^ (a * eg))) h) (back a w))

  -- Periods of the image of Ψ.
  Per : ℕ → Set
  Per k = ∀ x → TG.pow (q ^ k) (Ψ x) ≡ Ψ x

  P-sub : ∀ {a b} → a ≤ b → Per a → Per b → Per (b ∸ a)
  P-sub {a} {b} a≤b Pa Pb x = cancel a _ _ (trans (trans (TG.pow-pow (q ^ (b ∸ a)) (q ^ a) y)
      (trans (cong (λ m → TG.pow m y) ex) (Pb x))) (sym (Pa x)))
    where
    y = Ψ x
    ex : q ^ (b ∸ a) * q ^ a ≡ q ^ b
    ex = trans (sym (ℕP.^-distribˡ-+-* q (b ∸ a) a)) (cong (q ^_) (ℕP.m∸n+n≡m a≤b))

  -- The Frobenius periods d = suc ef of K_f and n = suc eg of K_g.
  Per-d : Per (suc ef)
  Per-d x = trans (sym (Ψ-pow (q ^ suc ef) x)) (cong Ψ (fixed x))
    where
    fixed : ∀ x → TF.pow (q ^ suc ef) x ≡ x
    fixed x = trans (cong (λ m → TF.pow (q ^ m) x) (sym (ℕP.*-identityʳ (suc ef)))) (TF.frob-period 1 x)

  Per-n : Per (suc eg)
  Per-n x = TG.frobenius-qⁿ (Ψ x)

  module Eu = LinearAlgebra.PeriodEuclid Per P-sub

  -- Counting: the image of K_f is inside the subfield of K_g of order q^k, which has q^k elements.
  image-count : (p r : ℕ) → Prime p → q ≡ p ^ r → multF p 𝟙 ≡ 𝟘 → (k : ℕ) → k ∣ suc eg → Per k
    → q ^ suc ef ≤ q ^ k
  image-count p r p-prime card-F char-F k k∣n Pk with SST.subfield-card p r p-prime card-F char-F k k∣n
  ... | xs , distinct , allsub , complete , len =
    let N = q ^ suc ef
        ys = map Ψ (allFin N)
        ys-distinct : AllPairs _≢_ ys
        ys-distinct = APP.map⁺ (AP.map (λ {x} {y} x≢y ψ → x≢y (FE.IsFieldEmb.injective E ψ)) (allFin⁺ N))
        ys⊆ : ∀ {w} → w ∈ ys → w ∈ xs
        ys⊆ w∈ys = subst (λ t → t ∈ xs) (sym (proj₂ (proj₂ (∈-map⁻ Ψ w∈ys))))
          (complete (Ψ (proj₁ (∈-map⁻ Ψ w∈ys))) (trans (frob^-pow k (Ψ (proj₁ (∈-map⁻ Ψ w∈ys)))) (Pk (proj₁ (∈-map⁻ Ψ w∈ys)))))
        len-ys : length ys ≡ N
        len-ys = trans (length-map Ψ (allFin N)) (length-allFin N)
    in subst (λ t → N ≤ t) len (subst (λ t → t ≤ length xs) len-ys (DL.length≤ ys xs ys-distinct ys⊆))

  -- The Euclid period, kept abstract so that `with` does not unfold the recursion on symbolic input.
  abstract
    euclid-period : ∃ λ k → Per k × (k ∣ suc ef) × (k ∣ suc eg)
    euclid-period = Eu.euclid (suc ef + suc eg) (suc ef) (suc eg) ℕP.≤-refl (s≤s z≤n) Per-d Per-n

  -- Divisibility from the Euclid period k: k = suc ef, and k ∣ suc eg.
  divisible : (p r : ℕ) → Prime p → q ≡ p ^ r → multF p 𝟙 ≡ 𝟘 → suc ef ∣ suc eg
  divisible p r p-prime card-F char-F with euclid-period
  ... | k , Pk , kd , kn =
    let hk = image-count p r p-prime card-F char-F k kn Pk
        1<q : 1 < q
        1<q = RIE.two≤ 𝟙 𝟘 1≢0F
        d≤k : suc ef ≤ k
        d≤k = ℕP.≮⇒≥ (λ k<d → ℕP.<⇒≱ (ℕP.^-monoʳ-< q 1<q k<d) hk)
        k≤d : k ≤ suc ef
        k≤d = ∣⇒≤ kd
        k≡d : k ≡ suc ef
        k≡d = ℕP.≤-antisym k≤d d≤k
    in subst (λ t → t ∣ suc eg) k≡d kn

-- The statement for an arbitrary embedding.
only-if : (p r : ℕ) → Prime p → q ≡ p ^ r → multF p 𝟙 ≡ 𝟘
  → (Ψ : TF.K → TG.K) → FE.IsFieldEmb Ψ → suc ef ∣ suc eg
only-if p r p-prime card-F char-F Ψ E = Only.divisible Ψ E p r p-prime card-F char-F
