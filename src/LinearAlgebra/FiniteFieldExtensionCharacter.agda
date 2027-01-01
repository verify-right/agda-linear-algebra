{-# OPTIONS --safe --without-K #-}
-- The quadratic character of an extension K = F_(q^d) of F = F_q, q = p + 1 odd, through the norm.
--
-- Let E be an `Extension (p+1) (m+1) Q` of F by K. Write N(x) = x^(1+q+⋯+q^m) for the norm of
-- `LinearAlgebra.FiniteFieldNormCharacter`, χ_F and χ_K for the quadratic characters of
-- `LinearAlgebra.FiniteFieldQuadraticCharacter`, and h, H for the Euler exponents: p = h + h and
-- Q = H + H + 1.
--   * `norm-embedded`: N(x) = embed a for a unique a ∈ F. Indeed N(x)^q = N(x), so N(x) is a
--     fixed point of Frobenius (`FrobeniusFixedField.fixed-preimage`).
--   * `χ-norm`: χ_K(x) = χ_F(a) whenever embed a = N(x).
--     Proof: (N x)^h = x^H (`FiniteFieldNormCharacter.euler-norm`), and embed is an injective ring map,
--     so a^h = 1 iff x^H = 1; both characters vanish at 0 since N(0) = 0.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.23 (norm) and
--   Theorem 2.14; the comparison of Euler exponents is the argument of S. Kopparty, The Weil bounds, §4.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.List.Base using (List; length)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Integer.Base using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
import Data.Nat.Solver
open Data.Nat.Solver.+-*-Solver using (solve; _:+_; _:*_; _:=_; con)

module LinearAlgebra.FiniteFieldExtensionCharacter {p m Q : ℕ} (E : Extension (suc p) (suc m) Q) where

open Extension E
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (foldr; replicate)
open import Algebra.Bundles using (CommutativeRing)

private
  RF : CommutativeRing _ _
  RF = record { isCommutativeRing = field-F }
  RK : CommutativeRing _ _
  RK = record { isCommutativeRing = field-K }
  module RKm = CommutativeRing RK
  module RFm = CommutativeRing RF

open import Algebra.Properties.CommutativeSemiring.Exp RFm.commutativeSemiring using () renaming (_^_ to _^F_)
open import Algebra.Properties.CommutativeSemiring.Exp RKm.commutativeSemiring using () renaming (_^_ to _^K_)
import Algebra.Properties.CommutativeSemiring.Exp RKm.commutativeSemiring as EK
import LinearAlgebra.FiniteFieldFrobenius field-K inverse-K nontrivial-K as FrobK
import LinearAlgebra.FiniteFieldNormCharacter field-K inverse-K nontrivial-K as NC
open NC using (geom; geom-pred)
open import LinearAlgebra.FrobeniusEmbedding E using (power-K; embed-power)
open import LinearAlgebra.FrobeniusFixedField E using (fixed-preimage)
  renaming (Fixed to FixedK)

-- The power of the Exp library agrees with the foldr power.
pow-foldr : ∀ n (x : Fin Q) → x ^K n ≡ power-K n x
pow-foldr zero x = refl
pow-foldr (suc n) x = cong (x *K_) (pow-foldr n x)

-- x^Q = x in K.
frob-K : ∀ x → x ^K Q ≡ x
frob-K x = trans (pow-foldr Q x) (FrobK.frobenius x)

-- embed commutes with powers.
embed-^ : ∀ n a → embed (a ^F n) ≡ embed a ^K n
embed-^ zero a = embed-one
embed-^ (suc n) a = trans (embed-mul a (a ^F n)) (cong (embed a *K_) (embed-^ n a))

private
  q = suc p

open import LinearAlgebra.FiniteFieldUnits field-K _≟_ inverse-K nontrivial-K using (cancel-left)
  renaming (UnitList to UnitListK)
open import LinearAlgebra.FiniteFieldUnits field-F _≟_ inverse-F nontrivial-F using ()
  renaming (UnitList to UnitListF)

-- N(x)^q = N(x), since x^(q^(m+1)) = x.
norm-fixed : ∀ x → (NC.norm p (suc m) x) ^K q ≡ NC.norm p (suc m) x
norm-fixed x with x ≟ zeroK
... | yes x0 = trans (NC.pow-zero p p (NC.norm-zero p m x0)) (sym (NC.norm-zero p m x0))
... | no x≢0 = trans (EK.^-assocʳ x s q) (trans split (trans (cong (s-pow *K_) ps1) (RKm.*-identityʳ s-pow)))
  where
  s = geom p (suc m)
  s-pow = x ^K s
  ps = p * s
  split : x ^K (s * q) ≡ s-pow *K (x ^K ps)
  split = trans (cong (x ^K_) (trans (ℕP.*-suc s p) (cong (s +_) (ℕP.*-comm s p)))) (EK.^-homo-* x s ps)
  Qeq : suc ps ≡ Q
  Qeq = trans (ℕP.+-comm 1 ps) (trans (NC.geom-pred p (suc m)) (sym card-K))
  ps1 : x ^K ps ≡ oneK
  ps1 = cancel-left x≢0 (trans (trans (cong (x ^K_) Qeq) (frob-K x)) (sym (RKm.*-identityʳ x)))

-- The norm lands in F.
norm-embedded : ∀ x → Σ (Fin (suc p)) λ a → embed a ≡ NC.norm p (suc m) x
norm-embedded x = fixed-preimage (NC.norm p (suc m) x) (trans (sym (pow-foldr q (NC.norm p (suc m) x))) (norm-fixed x))

------------------------------------------------------------------------
-- The characters.

module _ {UF : List (Fin (suc p))} (unitsF : UnitListF UF) (h : ℕ) (h>0 : 0 ℕ.< h) (lenF : length UF ≡ h + h)
         (negF : (-F oneF) ≢ oneF) (hp : h + h ≡ p)
         {UK : List (Fin Q)} (unitsK : UnitListK UK) (H : ℕ) (H>0 : 0 ℕ.< H) (lenK : length UK ≡ H + H)
         (negK : (-K oneK) ≢ oneK) (HH : H + H + 1 ≡ Q)
         where

  import LinearAlgebra.FiniteFieldQuadraticCharacter field-F _≟_ inverse-F nontrivial-F as QFm
  import LinearAlgebra.FiniteFieldQuadraticCharacter field-K _≟_ inverse-K nontrivial-K as QKm

  χF : Fin (suc p) → ℤ
  χF = QFm.χ unitsF h h>0 lenF negF

  χK : Fin Q → ℤ
  χK = QKm.χ unitsK H H>0 lenK negK

  -- χ_K(x) = χ_F(a) when embed a = N(x).
  χ-norm : ∀ x a → embed a ≡ NC.norm p (suc m) x → χK x ≡ χF a
  χ-norm x a ea = by-zero (x ≟ zeroK)
    where
    by-zero : Dec (x ≡ zeroK) → χK x ≡ χF a
    by-zero (yes x0) = trans (QKm.χ-zero unitsK H H>0 lenK negK x0)
      (sym (QFm.χ-zero unitsF h h>0 lenF negF
        (embed-injective (trans ea (trans (NC.norm-zero p m x0) (sym embed-zero))))))
    by-zero (no x≢0) = go (x ^K H ≟ oneK)
      where
      q^ : H + H + 1 ≡ suc p ^ suc m
      q^ = trans HH card-K
      a-half : embed (a ^F h) ≡ x ^K H
      a-half = trans (embed-^ h a) (trans (cong (_^K h) ea) (NC.euler-norm p h H (suc m) hp q^ x))
      a≢0 : a ≢ zeroF
      a≢0 a0 = NC.norm-nonzero p (suc m) x≢0 (trans (sym ea) (trans (cong embed a0) embed-zero))
      go : Dec (x ^K H ≡ oneK) → χK x ≡ χF a
      go (yes e) = trans (QKm.χ-square unitsK H H>0 lenK negK x≢0 e)
        (sym (QFm.χ-square unitsF h h>0 lenF negF a≢0
          (embed-injective (trans a-half (trans e (sym embed-one))))))
      go (no ne) = trans (QKm.χ-nonsquare unitsK H H>0 lenK negK x≢0 ne)
        (sym (QFm.χ-nonsquare unitsF h h>0 lenF negF a≢0
          (λ e → ne (trans (sym a-half) (trans (cong embed e) embed-one)))))
