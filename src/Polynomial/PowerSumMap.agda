{-# OPTIONS --safe --without-K #-}
-- Power sums commute with ring homomorphisms: powerSum (mapP f p) n ≈ f (powerSum p n).
-- The Newton recursion `Polynomial.PowerSumRecursion.powerSum-suc` uses only ring operations, so the proof is a
-- strong induction on n that transports each term along f.
-- Reference: I. G. Macdonald, Symmetric Functions and Hall Polynomials, 2nd ed., I (2.11').
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Polynomial.PowerSumMap {c₁ ℓ₁ c₂ ℓ₂} (R : CommutativeRing c₁ ℓ₁) (S : CommutativeRing c₂ ℓ₂)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
import Data.Sum.Base
import Relation.Binary.PropositionalEquality as P
import Polynomial.PowerSumRecursion R as PR
import Polynomial.PowerSumRecursion S as PS
import Polynomial.ListRing R as LR
import Polynomial.ListRing S as LS
import Polynomial.Map R S f hom as M
module R′ = CommutativeRing R
module S′ = CommutativeRing S
open IsRingHomomorphism hom using (*-homo; +-homo; 0#-homo; -‿homo; ⟦⟧-cong)
open import Algebra.Properties.Monoid.Mult R′.+-monoid using () renaming (_×_ to _×R_)
open import Algebra.Properties.Monoid.Mult S′.+-monoid using () renaming (_×_ to _×S_)
open import Algebra.MultipleHomomorphism R′.+-monoid S′.+-monoid f +-homo 0#-homo using (×-hom)
open import Relation.Binary.Reasoning.Setoid S′.setoid
open S′ using (_≈_; refl; sym; trans)

×-map : ∀ n x → (n ×S f x) ≈ f (n ×R x)
×-map n x = sym (×-hom n x)

delay-map : ∀ g n → PS.delay (λ m → f (g m)) n ≈ f (PR.delay g n)
delay-map g zero = sym 0#-homo
delay-map g (suc n) = refl

⊛-map : ∀ p s n → (M.mapP p PS.⊛ (λ m → f (s m))) n ≈ f ((p PR.⊛ s) n)
⊛-map [] s n = sym 0#-homo
⊛-map (a ∷ p) s n = trans (S′.+-cong (sym (*-homo a (s n)))
  (trans (PS.delay-cong (⊛-map p s) n) (delay-map (λ m → (p PR.⊛ s) m) n))) (sym (+-homo _ _))

⊛-map-tl : ∀ p s n → (LS.tl (M.mapP p) PS.⊛ (λ m → f (s m))) n ≈ f ((LR.tl p PR.⊛ s) n)
⊛-map-tl [] s n = sym 0#-homo
⊛-map-tl (a ∷ p) s n = ⊛-map p s n

×-cong : ∀ k {x y} → x ≈ y → (k ×S x) ≈ (k ×S y)
×-cong zero e = refl
×-cong (suc k) e = S′.+-cong e (×-cong k e)

-- The Newton step at n + 1, given the claim for all m ≤ n.
step : ∀ p n → (∀ m → m ≤ n → PS.powerSum (M.mapP p) m ≈ f (PR.powerSum p m)) →
  PS.powerSum (M.mapP p) (suc n) ≈ f (PR.powerSum p (suc n))
step p n ih = begin
    PS.powerSum (M.mapP p) (suc n)
      ≈⟨ PS.powerSum-suc (M.mapP p) n ⟩
    S′.- (suc n ×S LS.coeff (M.mapP p) (suc n)) S′.+ S′.- ((LS.tl (M.mapP p) PS.⊛ PS.powerSum (M.mapP p)) n)
      ≈⟨ S′.+-cong (S′.-‿cong (trans (×-cong (suc n) (M.map-coeff p (suc n))) (×-map (suc n) _))) (S′.-‿cong tail) ⟩
    S′.- f (suc n ×R LR.coeff p (suc n)) S′.+ S′.- f ((LR.tl p PR.⊛ PR.powerSum p) n)
      ≈⟨ S′.+-cong (sym (-‿homo _)) (sym (-‿homo _)) ⟩
    f (R′.- (suc n ×R LR.coeff p (suc n))) S′.+ f (R′.- ((LR.tl p PR.⊛ PR.powerSum p) n))
      ≈⟨ sym (+-homo _ _) ⟩
    f (R′.- (suc n ×R LR.coeff p (suc n)) R′.+ R′.- ((LR.tl p PR.⊛ PR.powerSum p) n))
      ≈⟨ ⟦⟧-cong (R′.sym (PR.powerSum-suc p n)) ⟩
    f (PR.powerSum p (suc n)) ∎
  where
  tail : (LS.tl (M.mapP p) PS.⊛ PS.powerSum (M.mapP p)) n ≈ f ((LR.tl p PR.⊛ PR.powerSum p) n)
  tail = trans (PS.⊛-local (LS.tl (M.mapP p)) n ih) (⊛-map-tl p (PR.powerSum p) n)

below : ∀ p n → ∀ m → m ≤ n → PS.powerSum (M.mapP p) m ≈ f (PR.powerSum p m)
below p zero zero z≤n = sym 0#-homo
below p (suc n) m le with NP.m≤n⇒m<n∨m≡n le
... | Data.Sum.Base.inj₁ lt = below p n m (NP.≤-pred lt)
... | Data.Sum.Base.inj₂ P.refl = step p n (below p n)

powerSum-map : ∀ p n → PS.powerSum (M.mapP p) n ≈ f (PR.powerSum p n)
powerSum-map p n = below p n n NP.≤-refl
