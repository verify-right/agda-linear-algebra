{-# OPTIONS --safe --without-K #-}
-- Composition law for the p-torsion defect of diagonal integer matrices.
--
-- Diagonal matrices diag(a₁,…,a_n) and diag(b₁,…,b_n) compose to diag(a₁b₁,…,a_n b_n), the pointwise product ⊙.
-- With `defect` = #{i : p ∣ dᵢ} (`Arithmetic.PrimeDefect`) and p prime, p ∣ aᵢbᵢ iff p ∣ aᵢ or p ∣ bᵢ, so
-- counting is inclusion–exclusion:
--
--     defect (a ⊙ b) + shared a b ≡ defect a + defect b,      shared a b = #{i : p ∣ aᵢ and p ∣ bᵢ}.
--
-- This is an `ExactLaw` with correction `shared`; it gives subadditivity d(a⊙b) ≤ d a + d b, the canonical
-- correction `corr` of `Arithmetic.DefectSubadditive`, and the order identity
--     torOrder (a ⊙ b) · p^shared ≡ torOrder a · torOrder b.
-- It is the diagonal case of dim ker(AB mod p) ≤ dim ker(A mod p) + dim ker(B mod p), which for general integer
-- matrices needs rank theory over 𝔽_p (not proved here).
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PrimeDefectComposition (p : ℕ) (pp : Prime p) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; _∣?_; ∣m⇒∣m*n; ∣n⇒∣m*n)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; cong; cong₂; trans; sym)
open import Arithmetic.PrimeDefect using (defect; torOrder; defect-order)
open import Arithmetic.DefectExactLawCore using (ExactLaw)
open import Arithmetic.DefectSubadditive using (Subadditive; corr; corr-canonical; corr-assoc)

private
  d = defect p pp
  t = torOrder p pp

-- Pointwise product: composition of diagonal matrices.
_⊙_ : ∀ {n} → Vec ℕ n → Vec ℕ n → Vec ℕ n
_⊙_ = zipWith _*_

-- The number of positions where both entries are divisible by p.
shared : ∀ {n} → Vec ℕ n → Vec ℕ n → ℕ
shared [] [] = 0
shared (x ∷ a) (y ∷ b) with p ∣? x | p ∣? y
... | yes _ | yes _ = suc (shared a b)
... | _ | _ = shared a b

inclusion-exclusion : ∀ {n} (a b : Vec ℕ n) → d (a ⊙ b) + shared a b ≡ d a + d b
inclusion-exclusion [] [] = refl
inclusion-exclusion (x ∷ a) (y ∷ b) with p ∣? x | p ∣? y | p ∣? (x * y)
... | yes _ | yes _ | yes _ = trans (cong suc (N.+-suc (d (a ⊙ b)) (shared a b)))
                                (trans (cong (λ z → suc (suc z)) ih) (sym (cong suc (N.+-suc (d a) (d b)))))
  where ih = inclusion-exclusion a b
... | yes _ | no _ | yes _ = cong suc ih
  where ih = inclusion-exclusion a b
... | no _ | yes _ | yes _ = trans (cong suc ih) (sym (N.+-suc (d a) (d b)))
  where ih = inclusion-exclusion a b
... | no _ | no _ | no _ = inclusion-exclusion a b
... | yes px | _ | no ¬pxy = contradiction (∣m⇒∣m*n y px) ¬pxy
... | _ | yes py | no ¬pxy = contradiction (∣n⇒∣m*n x py) ¬pxy
... | no ¬px | no ¬py | yes pxy with euclidsLemma x y pp pxy
...   | inj₁ px = contradiction px ¬px
...   | inj₂ py = contradiction py ¬py

law : ∀ {n} (a b : Vec ℕ n) → ExactLaw (d (a ⊙ b)) (shared a b) (d a) (d b)
law a b = record { exact = inclusion-exclusion a b }

subadditive : ∀ {n} → Subadditive {Vec ℕ n} _⊙_ d
subadditive a b = ExactLaw.subadditive (law a b)

-- The shared is the canonical correction.
shared-canonical : ∀ {n} (a b : Vec ℕ n) → shared a b ≡ corr _⊙_ d subadditive a b
shared-canonical a b = corr-canonical _⊙_ d subadditive a b (law a b)

⊙-assoc : ∀ {n} (a b c : Vec ℕ n) → a ⊙ (b ⊙ c) ≡ (a ⊙ b) ⊙ c
⊙-assoc [] [] [] = refl
⊙-assoc (x ∷ a) (y ∷ b) (z ∷ c) = cong₂ _∷_ (sym (N.*-assoc x y z)) (⊙-assoc a b c)

-- Both bracketings of three factors have the same total correction.
shared-assoc : ∀ {n} (a b c : Vec ℕ n) →
  corr _⊙_ d subadditive a (b ⊙ c) + corr _⊙_ d subadditive b c
  ≡ corr _⊙_ d subadditive (a ⊙ b) c + corr _⊙_ d subadditive a b
shared-assoc a b c = corr-assoc _⊙_ d subadditive (λ x y z → cong d (⊙-assoc x y z)) a b c

-- Orders of the Tor groups: torOrder (a ⊙ b) · p^shared ≡ torOrder a · torOrder b.
order-law : ∀ {n} (a b : Vec ℕ n) → t (a ⊙ b) * p ^ shared a b ≡ t a * t b
order-law a b = trans (cong₂ _*_ (defect-order p pp (a ⊙ b)) refl)
  (trans (sym (N.^-distribˡ-+-* p (d (a ⊙ b)) (shared a b)))
    (trans (cong (p ^_) (inclusion-exclusion a b))
      (trans (N.^-distribˡ-+-* p (d a) (d b))
        (cong₂ _*_ (sym (defect-order p pp a)) (sym (defect-order p pp b))))))
