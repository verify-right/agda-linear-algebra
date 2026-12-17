{-# OPTIONS --safe --without-K #-}
-- For a column Y, compute the nonnegative generator of
-- {d ∈ ℤ | dY ∈ im A}. Zero means no positive multiple exists.
module Integer.ImageMembership where
import Data.Empty
import Data.Fin.Base

open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
import Data.Nat.Divisibility as ND
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; _∣?_; ∣-refl; ∣⇒∣ᵤ; 0∣⇒≡0)
open import Data.Product.Base using (∃; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Freyd.ColumnImage Z.+-*-commutativeRing using (Image; turn)
open import Freyd.RelativeImage Z.+-*-commutativeRing using (module Multipliers)
open import Integer.WeakKernel using (integerWeakKernel)
open import Integer.PrincipalIdeal using (compute; module Principal)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no)

multiple : ∀ {m} → ℤ → Matrix m 1 → Matrix m 1
multiple d Y i j = Y i j * d

record Period {m n} (A : Matrix m n) (Y : Matrix m 1) : Set where
  constructor period
  field
    order : ℕ
    criterion : ∀ d → Image A (multiple d Y) ⇔ (+ order ∣ d)

  witness : Image A (multiple (+ order) Y)
  witness = Equivalence.from (criterion _) ∣-refl

  least : ∀ k → Image A (multiple (+ suc k) Y) → order ≤ suc k
  least k h = ND.∣⇒≤ (∣⇒∣ᵤ (Equivalence.to (criterion _) h))

  saturation? : Dec (∃ λ k → Image A (multiple (+ suc k) Y))
  saturation? with order in eq
  ... | suc k = yes (k , Equivalence.from (criterion _) (subst (λ d → + d ∣ + suc k) (sym eq) ∣-refl))
  ... | zero = no λ { (k , h) → impossible k
      (0∣⇒≡0 (subst (λ d → + d ∣ + suc k) eq (Equivalence.to (criterion _) h))) }
    where
    impossible : ∀ k → + suc k ≡ + 0 → Data.Empty.⊥
    impossible k ()

  member? : Dec (Image A Y)
  member? with + order ∣? + 1
  ... | yes p with Equivalence.from (criterion _) p
  ...   | X , e = yes (X , λ i j → trans (e i j) (Z.*-identityʳ _))
  member? | no ne = no λ { (X , e) → ne (Equivalence.to (criterion _)
    (X , λ i j → trans (e i j) (sym (Z.*-identityʳ _)))) }

compute-period : ∀ {m n} (A : Matrix m n) (Y : Matrix m 1) → Period A Y
compute-period A Y = period H.generator λ d → mk⇔
  (λ h → Equivalence.to (H.member d) (Equivalence.from (M.ideal d)
    (forward d (Equivalence.to (turn A (multiple d Y)) h))))
  (λ h → Equivalence.from (turn A (multiple d Y))
    (backward d (Equivalence.to (M.ideal d) (Equivalence.from (H.member d) h))))
  where
  module M = Multipliers integerWeakKernel (A ᵀ) (Y ᵀ)
  module H = Principal (compute M.values)
  open import Freyd.RelativeImage Z.+-*-commutativeRing using (Through)
  agree : ∀ d → M.scalar d · (Y ᵀ) ≋ multiple d Y ᵀ
  agree d Data.Fin.Base.zero j = trans (Z.+-identityʳ _) (Z.*-comm d (Y j Data.Fin.Base.zero))
  forward : ∀ d → Through (A ᵀ) (multiple d Y ᵀ) → Through (A ᵀ) (M.scalar d · (Y ᵀ))
  forward d (U , e) = U , ≋-trans e (≋-sym (agree d))
  backward : ∀ d → Through (A ᵀ) (M.scalar d · (Y ᵀ)) → Through (A ᵀ) (multiple d Y ᵀ)
  backward d (U , e) = U , ≋-trans e (agree d)
