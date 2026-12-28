{-# OPTIONS --safe --without-K #-}
-- Additive maps commute with finite sums and word sums, and a word sum with one nonzero term is that term.
--   `Additive.sum-add`  φ(Σᵢ fᵢ) = Σᵢ φ fᵢ            for any map φ with φ 0 = 0, φ(x+y) = φx + φy;
--   `Additive.box-add`  φ(Σ_{words σ} Fσ) = Σ_σ φ(Fσ)  (`Matrix.Determinant.box`);
--   `sum-single`        if fⱼ = 0 for j ≠ i then Σ f = fᵢ;
--   `box-single`        if Fσ = 0 for σ ≠ σ₀ then box F = F σ₀.
-- `Matrix.Determinant.Hom.box-hom` is the case of a ring homomorphism; no multiplicativity is needed here.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.AdditiveBox {c ℓ} (S : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; head)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary using (¬_)
import Algebra.Properties.CommutativeMonoid.Sum as SumP
import Matrix.Determinant as Det
open CommutativeRing S
open SumP +-commutativeMonoid using (sum; sum-cong-≋)
open import Algebra.FinSumSupport +-monoid public using (sum-single) renaming (sum-zeros to sum-zero)
import Algebra.FinSum as FinSum
open import Algebra.WordSum as WordSum using (IsWordSum)
open Det S using (box; box-cong; box-const-zero)

private variable m d n : ℕ

module Additive {c′ ℓ′} (T : CommutativeRing c′ ℓ′) (φ : Carrier → CommutativeRing.Carrier T)
  (φ0 : CommutativeRing._≈_ T (φ 0#) (CommutativeRing.0# T))
  (φ+ : ∀ x y → CommutativeRing._≈_ T (φ (x + y)) (CommutativeRing._+_ T (φ x) (φ y))) where
  private
    module T = CommutativeRing T
    module TS = SumP T.+-commutativeMonoid
    module TB = Det T

  sum-add : (f : Fin n → Carrier) → φ (sum f) T.≈ TS.sum (λ i → φ (f i))
  sum-add = FinSum.hom T.+-monoid φ φ+ φ0

  box-add : (F : Vec (Fin m) d → Carrier) → φ (box F) T.≈ TB.box (λ σ → φ (F σ))
  -- The word sum over S is taken up to _≡_, so that φ need not respect _≈_.
  box-add {m = m} {d = d} = WordSum.hom (P.setoid Carrier) T.setoid {S = λ d → box {d = d}} strict (TB.box-rules {m})
    (λ _ → TS.sum-cong-≋ {m}) φ (λ e → T.reflexive (P.cong φ e)) (λ _ → sum-add) d
    where
    strict : IsWordSum (P.setoid Carrier) [] (_∷_ {A = Fin m}) (λ _ → sum) (λ d → box {d = d})
    strict = record { at-nil = λ _ → P.refl ; at-cons = λ _ _ → P.refl }

box-zero : (F : Vec (Fin m) d → Carrier) → (∀ σ → F σ ≈ 0#) → box F ≈ 0#
box-zero {d = d} F h = trans (box-cong {d = d} {F = F} {G = λ _ → 0#} h) (box-const-zero {d = d})

box-single : (F : Vec (Fin m) d → Carrier) (σ₀ : Vec (Fin m) d) → (∀ σ → ¬ (σ ≡ σ₀) → F σ ≈ 0#) → box F ≈ F σ₀
box-single {d = zero} F [] h = refl
box-single {d = suc d} F (a₀ ∷ σ₀) h = trans
  (sum-single (λ a → box (λ v → F (a ∷ v))) a₀ (λ a ne → box-zero (λ v → F (a ∷ v)) (λ σ → h (a ∷ σ) (λ e → ne (P.cong head e)))))
  (box-single (λ v → F (a₀ ∷ v)) σ₀ (λ σ ne → h (a₀ ∷ σ) (λ e → ne (P.cong (λ u → Data.Vec.Base.tail u) e))))
