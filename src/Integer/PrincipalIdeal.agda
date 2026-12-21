{-# OPTIONS --safe --without-K #-}
-- A generator of a finitely generated integer ideal with coefficients
-- in both directions. The empty family generates the zero ideal.
module Integer.PrincipalIdeal where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to z; suc to s)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣n⇒∣m*n; _∣?_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
  using (sum; sum-cong-≋; *-distribˡ-sum)
open import Integer.Bezout using (Bezout; bezout; bezout-of)
open import Integer.Operations using (bezout-top)
open import Integer.Smith using (∣-sum)
open import Data.Product.Base using (∃; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)

Combination : ∀ {k} → (Fin k → ℤ) → (Fin k → ℤ) → ℤ
Combination v g = sum (λ i → v i * g i)

scale : ∀ {k} a (v g : Fin k → ℤ) →
  Combination (λ i → a * v i) g ≡ a * Combination v g
scale a v g = trans (sum-cong-≋ (λ i → Z.*-assoc a (v i) (g i)))
  (sym (*-distribˡ-sum a (λ i → v i * g i)))

record Principal {k} (g : Fin k → ℤ) : Set where
  constructor principal
  field
    generator : ℕ
    coefficients : Fin k → ℤ
    generates : Combination coefficients g ≡ + generator
    divides-all : ∀ i → + generator ∣ g i

  member : ∀ d → (∃ λ v → Combination v g ≡ d) ⇔ (+ generator ∣ d)
  member d = mk⇔ (λ (v , e) → subst (+ generator ∣_) e
    (∣-sum _ (λ i → v i * g i) (λ i → ∣n⇒∣m*n (v i) (divides-all i))))
    λ { (divides a eq) → (λ i → a * coefficients i) ,
      trans (scale a coefficients g) (trans (cong (a *_) generates) (sym eq)) }

compute : ∀ {k} (g : Fin k → ℤ) → Principal g
compute {zero} g = principal 0 (λ ()) refl (λ ())
compute {suc k} g = tail (compute (λ i → g (s i)))
  where
  tail : Principal (λ i → g (s i)) → Principal g
  tail (principal d v eq dv) = from-bezout (bezout-of (g z) (+ d))
    where
    from-bezout : Bezout (g z) (+ d) → Principal g
    from-bezout B@(bezout h x y a b ex ey _) = principal h w hit each
      where
      w : Fin (suc k) → ℤ
      w z = a
      w (s i) = b * v i

      hit : Combination w g ≡ + h
      hit = trans (cong (λ u → a * g z Data.Integer.Base.+ u) (trans (scale b v (λ i → g (s i)))
        (cong (b *_) eq))) (bezout-top B)

      each : ∀ i → + h ∣ g i
      each z = divides x (trans ex (Z.*-comm (+ h) x))
      each (s i) = ∣-trans (divides y (trans ey (Z.*-comm (+ h) y))) (dv i)

member? : ∀ {k} (g : Fin k → ℤ) d → Dec (∃ λ v → Combination v g ≡ d)
member? g d = on-generator (compute g)
  where
  on-generator : Principal g → Dec (∃ λ v → Combination v g ≡ d)
  on-generator h = on-div (+ Principal.generator h ∣? d)
    where
    on-div : Dec (+ Principal.generator h ∣ d) → Dec (∃ λ v → Combination v g ≡ d)
    on-div (yes p) = yes (Equivalence.from (Principal.member h d) p)
    on-div (no ne) = no λ v → ne (Equivalence.to (Principal.member h d) v)
