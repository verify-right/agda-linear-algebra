{-# OPTIONS --safe --without-K #-}
-- ∧² is multiplicative: the 2×2 Cauchy–Binet formula, for the minors mn B i k j l = B_ij B_kl − B_il B_kj,
--     mn (A·B) i k j l = Σ_{r<s} mn A i k r s · mn B r s j l            (`wedge²-mul`),
-- over any commutative ring.
-- Proof. Expanding the two products of sums, mn (A·B) i k j l = Σ_r Σ_s T r s with
-- T r s = A_ir A_ks · mn B r s j l (`expand`). T r r = 0, so `Finite.SumRing.split-pairs` reduces the double sum to the
-- pairs r < s, where T r s + T s r = (A_ir A_ks − A_is A_kr) · mn B r s j l because mn B s r j l = − mn B r s j l.
-- The general Cauchy–Binet formula for d×d minors is `Matrix.CauchyBinet` (agda-linear-algebra); this module
-- avoids its determinant normal forms for the case d = 2.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959, Chapter I, §2.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.ExteriorSquareComposition {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing using (Ring)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (_+_; _*_; -_; 0#; 1#)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; _·_; sum)
import Finite.SumRing Ring as SR
open import Arithmetic.ExteriorSquare isRing using (mn; mn-row; mn-same-row)
import Ring.IntegerSolver Ring as S
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

module _ {m} (U V : Matrix m m) (i k j l : Fin m) where

  F G Tt : Fin m → Fin m → A
  F r s = (U i r * V r j) * (U k s * V s l)
  G r s = (U i r * V r l) * (U k s * V s j)
  Tt r s = U i r * U k s * mn V r s j l

  F≡G+T : ∀ r s → F r s ≡ G r s + Tt r s
  F≡G+T r s = S.solve 6 (λ air aks brj bsl brl bsj →
      (air S.:* brj) S.:* (aks S.:* bsl) S.:=
      (air S.:* brl) S.:* (aks S.:* bsj) S.:+ air S.:* aks S.:* (brj S.:* bsl S.:+ S.:- (brl S.:* bsj)))
    refl (U i r) (U k s) (V r j) (V s l) (V r l) (V s j)

  Tt-diag : ∀ r → Tt r r ≡ 0#
  Tt-diag r = trans (cong (λ t → U i r * U k r * t) (mn-same-row V r j l)) (CommutativeRing.zeroʳ Ring _)

  Tt-pair : ∀ r s → Tt r s + Tt s r ≡ mn U i k r s * mn V r s j l
  Tt-pair r s = trans (cong (λ t → Tt r s + U i s * U k r * t) (mn-row V r s j l))
    (S.solve 5 (λ air aks ais akr M →
        air S.:* aks S.:* M S.:+ ais S.:* akr S.:* (S.:- M) S.:=
        (air S.:* aks S.:+ S.:- (ais S.:* akr)) S.:* M)
      refl (U i r) (U k s) (U i s) (U k r) (mn V r s j l))

  -- mn (A·B) i k j l = Σ_{r<s} mn U i k r s · mn V r s j l.
  wedge²-mul : mn (U · V) i k j l ≡ sum (λ r → sum (λ s → SR.wt r s (mn U i k r s * mn V r s j l)))
  wedge²-mul = trans step₁ (trans step₂ step₃)
    where
    X Y : A
    X = (U · V) i j * (U · V) k l
    Y = (U · V) i l * (U · V) k j
    ΣG ΣT : A
    ΣG = sum (λ r → sum (λ s → G r s))
    ΣT = sum (λ r → sum (λ s → Tt r s))
    X≡ : X ≡ ΣG + ΣT
    X≡ = trans (SR.sum-mul (λ r → U i r * V r j) (λ s → U k s * V s l))
      (trans (SR.sum-cong (λ r → SR.sum-cong (F≡G+T r)))
        (trans (SR.sum-cong (λ r → SR.sum-add (G r) (Tt r)))
          (SR.sum-add (λ r → sum (G r)) (λ r → sum (Tt r)))))
    Y≡ : Y ≡ ΣG
    Y≡ = SR.sum-mul (λ r → U i r * V r l) (λ s → U k s * V s j)
    step₁ : mn (U · V) i k j l ≡ ΣT
    step₁ = trans (cong₂ (λ x y → x + - y) X≡ Y≡) (S.solve 2 (λ g t → (g S.:+ t) S.:+ S.:- g S.:= t) refl ΣG ΣT)
    step₂ : ΣT ≡ sum (λ r → sum (λ s → SR.wt r s (Tt r s + Tt s r)))
    step₂ = SR.split-pairs Tt Tt-diag
    step₃ : sum (λ r → sum (λ s → SR.wt r s (Tt r s + Tt s r))) ≡ sum (λ r → sum (λ s → SR.wt r s (mn U i k r s * mn V r s j l)))
    step₃ = SR.sum-cong (λ r → SR.sum-cong (λ s → cong (SR.wt r s) (Tt-pair r s)))
