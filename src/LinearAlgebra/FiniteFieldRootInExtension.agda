{-# OPTIONS --safe --without-K #-}
-- Root existence: an irreducible f of degree n over F_q has a root in K = F_q[X]/(g), where g is
-- irreducible of the same degree n.
--
-- Let G = X^(qⁿ) + (−1)·X over F_q (`LinearAlgebra.FiniteFieldBaseChange.G`). Then
--   * f divides G (`f-divides-G`), by the Frobenius identity `Tower.X-frobenius-divides` of F_q[X]/(f);
--   * G has degree qⁿ (`G-degree`), so its image mapP G has degree qⁿ in K[X];
--   * the image mapP G vanishes at every element of K (`BC.eval-G`);
--   * f has degree n, so mapP f has degree n, and mapP f divides mapP G (`BC.map-divides`).
-- `FiniteFieldRoots.root-exists` applied to the list `allFin (qⁿ)` of all elements of K (duplicate-free by
-- `allFin⁺`, complete by `∈-allFin`) gives α ∈ K with eval (mapP f) α = 0.
-- Reference: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 2.14 (an irreducible f of degree n
-- has a root in F_{qⁿ}); the argument with the product of linear factors is `FiniteFieldRoots`.
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _≤_; _<_; _^_)
import Data.Nat.Properties as ℕP
import Data.Nat.Base as ℕ
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
import Data.Fin.Base
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; length; allFin; tabulate)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺)
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.List.Properties using (length-tabulate)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
import LinearAlgebra.FiniteFieldTower as FFT
import Polynomial.ListRing
import Algebra.Polynomial.Congruence
import Algebra.Polynomial.Degree
import Algebra.Polynomial.Base
import Algebra.Polynomial.MonogenicField
import LinearAlgebra.FiniteFieldRoots

module LinearAlgebra.FiniteFieldRootInExtension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  where

open import Algebra.Polynomial.Base isFieldF
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
module TF = FFT.Tower isFieldF inverseF 1≢0F f ef I
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import Algebra.Polynomial.Base TG.isField as PK
import LinearAlgebra.FiniteFieldRoots TG.isField _≟_ TG.inverse TG.nontrivial as RT
import Algebra.Polynomial.Degree TG.isField _≟_ as DK
import Algebra.Polynomial.Degree isFieldF _≟_ as DF
import Algebra.Polynomial.MonogenicField isFieldF _≟_ inverseF as MF

private
  RF : CommutativeRing _ _
  RF = record { isCommutativeRing = isFieldF }
  module RFR = CommutativeRing RF
  module FR = IsCommutativeRing isFieldF
  module PL = Polynomial.ListRing RF
  module CF = Algebra.Polynomial.Congruence isFieldF

------------------------------------------------------------------------
-- Coefficients of X^k and of G = X^Q + (−1)·X, where Q = qⁿ = q^(suc e).

private
  coeff-X : ∀ n → 2 ≤ n → PL.coeff PL.X n ≡ 0#
  coeff-X zero ()
  coeff-X (suc zero) (s≤s ())
  coeff-X (suc (suc n)) _ = refl

  coeff-pow-top : ∀ k → PL.coeff (CF.power PL.X k) k ≡ 1#
  coeff-pow-top zero = refl
  coeff-pow-top (suc k) = trans (PL.at (PL.X-shift (CF.power PL.X k)) (suc k)) (coeff-pow-top k)

  coeff-pow-above : ∀ k n → k < n → PL.coeff (CF.power PL.X k) n ≡ 0#
  coeff-pow-above zero zero ()
  coeff-pow-above zero (suc n) _ = refl
  coeff-pow-above (suc k) zero ()
  coeff-pow-above (suc k) (suc n) (s≤s p) =
    trans (PL.at (PL.X-shift (CF.power PL.X k)) (suc n)) (coeff-pow-above k n p)

-- Two distinct elements of a finite field force at least two elements.
two≤ : ∀ {m} (x y : Fin m) → x ≢ y → 2 ≤ m
two≤ {zero} () _ _
two≤ {suc zero} x y x≢y = ⊥-elim (x≢y (trans (fin1 x) (sym (fin1 y))))
  where
  fin1 : ∀ (z : Fin 1) → z ≡ F.zero
  fin1 F.zero = refl
  fin1 (F.suc ())
two≤ {suc (suc m)} _ _ _ = s≤s (s≤s z≤n)

-- Additive inverses in F_q are unique; in particular −0 = 0.
fneg-unique : ∀ {x y z} → x ⊕ y ≡ 𝟘 → x ⊕ z ≡ 𝟘 → y ≡ z
fneg-unique {x} {y} {z} h1 h2 = trans (sym (FR.+-identityʳ y))
  (trans (cong (y ⊕_) (sym h2))
  (trans (sym (FR.+-assoc y x z))
  (trans (cong (_⊕ z) (trans (FR.+-comm y x) h1))
         (FR.+-identityˡ z))))

fneg-zero : ⊖ 𝟘 ≡ 𝟘
fneg-zero = fneg-unique (FR.-‿inverseʳ 𝟘) (FR.+-identityʳ 𝟘)

G-degree : 2 ≤ q ^ suc eg → DF.Degree BC.G (q ^ suc eg)
G-degree Q2 = DF.degree-at lead above
  where
  Q = q ^ suc eg
  coeffG : ∀ n → PL.coeff BC.G n ≡ PL.coeff (CF.power PL.X Q) n + PL.coeff (-ₚ PL.X) n
  coeffG n = PL.coeff-+ (CF.power PL.X Q) (-ₚ PL.X) n
  coeffG-top : PL.coeff BC.G Q ≡ 1#
  coeffG-top = trans (coeffG Q) (trans (cong₂ _+_ (coeff-pow-top Q)
                                    (trans (PL.coeff-neg PL.X Q) (trans (cong ⊖_ (coeff-X Q Q2)) fneg-zero)))
                                  (RFR.+-identityʳ 1#))
  lead : PL.coeff BC.G Q ≢ 0#
  lead c≡0 = 1≢0F (trans (sym coeffG-top) c≡0)
  above : ∀ n → Q < n → PL.coeff BC.G n ≡ 0#
  above n Q<n = trans (coeffG n) (trans (cong₂ _+_ (coeff-pow-above Q n Q<n)
                                    (trans (PL.coeff-neg PL.X n) (trans (cong ⊖_ (coeff-X n (ℕP.≤-trans Q2 (ℕP.≤-trans (ℕP.n≤1+n Q) Q<n)))) fneg-zero)))
                                  (RFR.+-identityʳ 0#))

-- f divides G in F_q[X] when suc eg = m · suc ef: the identity x^(q^(suc eg)) = x holds on F_{q^(suc ef)}
-- because suc eg is a multiple of suc ef (`TF.X-frobenius-period-divides`).
f-divides-G : ∀ m → suc eg ≡ m ℕ.* suc ef → f ∣ BC.G
f-divides-G m eq = subst (λ k → f ∣ (CF.power X k +ₚ (-ₚ X)))
  (cong (q ^_) (trans (ℕP.*-comm (suc ef) m) (sym eq)))
  (TF.X-frobenius-period-divides m)

-- The root of mapP f in K, from `FiniteFieldRoots.root-exists` on the list of all elements of K.
root-in-extension : ∀ m → suc eg ≡ m ℕ.* suc ef → Σ (Fin (q ^ suc eg)) (λ α → PK.eval (BC.mapP f) α ≡ TG.0K)
root-in-extension m eq = RT.root-exists (allFin Q) (allFin⁺ Q) (λ a → ∈-allFin a) BC.eval-G degg pg degp (s≤s z≤n)
  where
  Q = q ^ suc eg
  Q2 : 2 ≤ Q
  Q2 = two≤ TG.1K TG.0K TG.nontrivial
  degg : DK.Degree (BC.mapP BC.G) (length (allFin Q))
  degg = subst (DK.Degree (BC.mapP BC.G)) (sym (length-tabulate {n = Q} (λ i → i))) (BC.map-degree (G-degree Q2))
  pg : BC.mapP f PK.∣ BC.mapP BC.G
  pg = BC.map-divides (f-divides-G m eq)
  degp : DK.Degree (BC.mapP f) (suc ef)
  degp = BC.map-degree (MF.Irreducible.f-degree I)
