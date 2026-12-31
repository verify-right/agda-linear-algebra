{-# OPTIONS --safe --without-K #-}
-- The characteristic polynomial divides a power of every polynomial that annihilates the matrix.
--
-- Let N be an n × n matrix over a commutative ring B and F ∈ B[X] with F(N) = 0. Then
-- det(X·I − N) divides Fⁿ in B[X] (`charpoly-divides`).
--
-- Proof. In any ring, if W and D commute, then F(W + D) = F(W) + D·Q for a Q computed from F, W, D
-- (`Horner.shift-horner`; one Horner step: Z·G(Z) − W·G(W) = D·G(Z) + W·(G(Z) − G(W))). Take matrices over B[X],
-- W = N, D = X·I − N, so W + D = X·I. Then F(X)·I = F(X·I) = F(N) + D·Q = D·Q, and taking determinants gives
-- F(X)ⁿ = det D · det Q (`Matrix.Determinant.det-mul`). The argument works for any commutative B-algebra P and x ∈ P in
-- place of B[X] and X (`divides-power`).
-- References: H. Lombardi, C. Quitté, Commutative Algebra: Constructive Methods, Springer, 2015, Chapter III, §3,
--   arXiv:1605.04832. Lean: TauCeti `Matrix.isIntegral_charpoly_coeff`
--   (TauCeti/LinearAlgebra/Matrix/Charpoly/IsIntegral.lean) takes the same route.
open import Algebra.Bundles using (CommutativeRing; Ring)
module Algebra.NormIntegralCharpoly {b ℓb} (B : CommutativeRing b ℓb) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base as L using (List; []; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Function.Base using (_∘_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Properties.Ring as RingProperties
import Algebra.Properties.Semiring.Exp
import Matrix.Base
import Matrix.SquareRing
import Matrix.Determinant
import Matrix.Determinant.Hom
import Algebra.FreeAlgebraNorm
import Polynomial.ListRing
import Polynomial.Multivariate
import Ring.IntegerSolver
import Algebra.FreeAlgebraNormCharpoly
private
  module B = CommutativeRing B

------------------------------------------------------------------------
-- Horner evaluation in a ring that need not be commutative.

module Horner {t ℓt} (T : Ring t ℓt) where
  open Ring T
  open import Relation.Binary.Reasoning.Setoid setoid

  horner : List Carrier → Carrier → Carrier
  horner [] z = 0#
  horner (a ∷ p) z = a + z * horner p z

  horner-cong : ∀ {α} {A : Set α} (σ σ′ : A → Carrier) → (∀ a → σ a ≈ σ′ a) → ∀ {z z′} → z ≈ z′ →
    ∀ p → horner (L.map σ p) z ≈ horner (L.map σ′ p) z′
  horner-cong σ σ′ e zz [] = refl
  horner-cong σ σ′ e zz (a ∷ p) = +-cong (e a) (*-cong zz (horner-cong σ σ′ e zz p))

  -- F(W + D) = F(W) + D·Q when W·D = D·W.
  module _ (W D : Carrier) (wd : W * D ≈ D * W) where

    quotient : List Carrier → Carrier
    quotient [] = 0#
    quotient (a ∷ p) = horner p (W + D) + W * quotient p

    shift-horner : ∀ p → horner p (W + D) ≈ horner p W + D * quotient p
    shift-horner [] = sym (trans (+-identityˡ (D * 0#)) (zeroʳ D))
    shift-horner (a ∷ p) = begin
      a + (W + D) * G                         ≈⟨ +-congˡ (distribʳ G W D) ⟩
      a + (W * G + D * G)                     ≈⟨ +-congˡ (+-congʳ (*-congˡ (shift-horner p))) ⟩
      a + (W * (G′ + D * q) + D * G)          ≈⟨ +-congˡ (+-congʳ (distribˡ W G′ (D * q))) ⟩
      a + ((W * G′ + W * (D * q)) + D * G)    ≈⟨ +-congˡ (+-congʳ (+-congˡ swap)) ⟩
      a + ((W * G′ + D * (W * q)) + D * G)    ≈⟨ +-congˡ (+-assoc (W * G′) (D * (W * q)) (D * G)) ⟩
      a + (W * G′ + (D * (W * q) + D * G))    ≈⟨ sym (+-assoc a (W * G′) _) ⟩
      (a + W * G′) + (D * (W * q) + D * G)    ≈⟨ +-congˡ (trans (+-comm (D * (W * q)) (D * G)) (sym (distribˡ D G (W * q)))) ⟩
      (a + W * G′) + D * (G + W * q)          ∎
      where
      G = horner p (W + D)
      G′ = horner p W
      q = quotient p
      swap : W * (D * q) ≈ D * (W * q)
      swap = trans (sym (*-assoc W D q)) (trans (*-congʳ wd) (*-assoc D W q))

-- Additive and multiplicative maps preserve Horner evaluation.
horner-hom : ∀ {t ℓt u ℓu} (T : Ring t ℓt) (U : Ring u ℓu) (ρ : Ring.Carrier T → Ring.Carrier U) →
  (∀ y z → Ring._≈_ U (ρ (Ring._+_ T y z)) (Ring._+_ U (ρ y) (ρ z))) →
  (∀ y z → Ring._≈_ U (ρ (Ring._*_ T y z)) (Ring._*_ U (ρ y) (ρ z))) →
  Ring._≈_ U (ρ (Ring.0# T)) (Ring.0# U) →
  ∀ {α} {A : Set α} (σ : A → Ring.Carrier T) z p →
  Ring._≈_ U (Horner.horner U (L.map (ρ ∘ σ) p) (ρ z)) (ρ (Horner.horner T (L.map σ p) z))
horner-hom T U ρ +-homo *-homo 0-homo σ z [] = Ring.sym U 0-homo
horner-hom T U ρ +-homo *-homo 0-homo σ z (a ∷ p) = Ring.trans U
  (Ring.+-congˡ U (Ring.trans U (Ring.*-congˡ U (horner-hom T U ρ +-homo *-homo 0-homo σ z p)) (Ring.sym U (*-homo z _))))
  (Ring.sym U (+-homo (σ a) _))

------------------------------------------------------------------------
-- The divisibility over a commutative B-algebra P.

module _ {p ℓp} (P : CommutativeRing p ℓp) (κ : B.Carrier → CommutativeRing.Carrier P)
  (κ-hom : IsRingHomomorphism B.rawRing (CommutativeRing.rawRing P) κ) (x : CommutativeRing.Carrier P) {n : ℕ} where
  private
    module P = CommutativeRing P
    module κ = IsRingHomomorphism κ-hom
    module MB = Matrix.Base B.semiring
    module MP = Matrix.Base P.semiring
    𝔹 = Matrix.SquareRing.Mat B n
    ℙ = Matrix.SquareRing.Mat P n
    module ℙ = Ring ℙ
    module HB = Horner 𝔹
    module HP = Horner ℙ
    open Algebra.FreeAlgebraNormCharpoly.Shift B P using (shift)
    open Matrix.Determinant P using (det; det-cong; det-mul)
    open Algebra.FreeAlgebraNorm P using (det-scalar)
    open Algebra.Properties.Semiring.Exp P.semiring using (_^_)
    open Polynomial.ListRing P using (eval)
    open RingProperties ℙ using (-‿distribˡ-*; -‿distribʳ-*)
    open Ring.IntegerSolver P using (solve; _:=_; _:+_; _:*_; :-_)

  -- Scalar matrices over B and over P, and entrywise κ.
  σ : B.Carrier → MB.Matrix n n
  σ a i j = a B.* MB.I i j

  private
    τ : B.Carrier → MP.Matrix n n
    τ a i j = κ a P.* MP.I i j

    Kκ : MB.Matrix n n → MP.Matrix n n
    Kκ A i j = κ (A i j)

    κ-I : ∀ {m} (i j : Fin m) → κ (MB.I i j) P.≈ MP.I i j
    κ-I zero zero = κ.1#-homo
    κ-I zero (suc j) = κ.0#-homo
    κ-I (suc i) zero = κ.0#-homo
    κ-I (suc i) (suc j) = κ-I i j

    Kκ-+ : ∀ A C → Kκ (Ring._+_ 𝔹 A C) MP.≋ ℙ._+_ (Kκ A) (Kκ C)
    Kκ-+ A C i j = κ.+-homo (A i j) (C i j)

    Kκ-* : ∀ A C → Kκ (A MB.· C) MP.≋ (Kκ A MP.· Kκ C)
    Kκ-* A C i j = P.trans (Hom.sum-hom {n} (λ l → A i l B.* C l j)) (MP.sum-cong-≋ {n} (λ l → κ.*-homo (A i l) (C l j)))
      where module Hom = Matrix.Determinant.Hom B P κ κ-hom

    Kκ-σ : ∀ a → τ a MP.≋ Kκ (σ a)
    Kκ-σ a i j = P.sym (P.trans (κ.*-homo a (MB.I i j)) (P.*-congˡ (κ-I i j)))

    -- Σₗ (u·Iᵢₗ)(v·Iₗⱼ) = (u·v)·Iᵢⱼ.
    scalar-· : ∀ u v i j → ((λ i j → u P.* MP.I i j) MP.· (λ i j → v P.* MP.I i j)) i j P.≈ (u P.* v) P.* MP.I i j
    scalar-· u v i j = P.trans (MP.sum-cong-≋ {n} (λ l → solve 4 (λ u v e f → (u :* e) :* (v :* f) := e :* (u :* (v :* f))) P.refl u v (MP.I i l) (MP.I l j)))
      (P.trans (MP.delta-left i (λ l → u P.* (v P.* MP.I l j))) (P.sym (P.*-assoc u v (MP.I i j))))

    Z : MP.Matrix n n
    Z i j = x P.* MP.I i j

  -- F(x·I) = F(x)·I.
  scalar-horner : ∀ F → HP.horner (L.map τ F) Z MP.≋ (λ i j → eval (L.map κ F) x P.* MP.I i j)
  scalar-horner [] i j = P.sym (P.zeroˡ (MP.I i j))
  scalar-horner (a ∷ F) i j = P.trans (P.+-congˡ (P.trans
      (MP.·-cong {A = Z} {A′ = Z} {B = HP.horner (L.map τ F) Z} {B′ = λ i j → y P.* MP.I i j} (λ _ _ → P.refl) (scalar-horner F) i j)
      (scalar-· x y i j)))
    (P.sym (P.distribʳ (MP.I i j) (κ a) (x P.* y)))
    where y = eval (L.map κ F) x

  module _ (N : MB.Matrix n n) where
    private
      W = Kκ N
      D = shift x W

      Z≋W+D : Z MP.≋ ℙ._+_ W D
      Z≋W+D i j = solve 2 (λ z w → z := w :+ (z :+ (:- w))) P.refl (x P.* MP.I i j) (W i j)

      scalar-comm : ∀ (A : MP.Matrix n n) → (A MP.· Z) MP.≋ (Z MP.· A)
      scalar-comm A i j = begin
        MP.sum {n} (λ l → A i l P.* (x P.* MP.I l j))
          ≈⟨ MP.sum-cong-≋ {n} (λ l → P.trans (P.*-congˡ (P.*-comm x (MP.I l j))) (P.sym (P.*-assoc (A i l) (MP.I l j) x))) ⟩
        MP.sum {n} (λ l → (A i l P.* MP.I l j) P.* x)  ≈⟨ P.sym (MP.*-distribʳ-sum {n} x (λ l → A i l P.* MP.I l j)) ⟩
        MP.sum {n} (λ l → A i l P.* MP.I l j) P.* x    ≈⟨ P.*-congʳ (MP.delta-right j (A i)) ⟩
        A i j P.* x                                   ≈⟨ P.*-comm (A i j) x ⟩
        x P.* A i j                                   ≈⟨ P.*-congˡ (MP.delta-left i (λ l → A l j)) ⟨
        x P.* MP.sum {n} (λ l → MP.I i l P.* A l j)    ≈⟨ MP.*-distribˡ-sum {n} x (λ l → MP.I i l P.* A l j) ⟩
        MP.sum {n} (λ l → x P.* (MP.I i l P.* A l j))  ≈⟨ MP.sum-cong-≋ {n} (λ l → P.sym (P.*-assoc x (MP.I i l) (A l j))) ⟩
        MP.sum {n} (λ l → (x P.* MP.I i l) P.* A l j)  ∎
        where open import Relation.Binary.Reasoning.Setoid P.setoid

      wd : (W MP.· D) MP.≋ (D MP.· W)
      wd = ℙ.trans (ℙ.distribˡ W Z (ℙ.-_ W)) (ℙ.trans (ℙ.+-cong (scalar-comm W)
        (ℙ.trans (ℙ.sym (-‿distribʳ-* W W)) (-‿distribˡ-* W W))) (ℙ.sym (ℙ.distribʳ W Z (ℙ.-_ W))))

    -- Fⁿ(x) = det(x·I − N)·det Q, when F(N) = 0.
    divides-power : ∀ F → HB.horner (L.map σ F) N MB.≋ MB.O →
      Σ P.Carrier λ q → eval (L.map κ F) x ^ n P.≈ q P.* det (shift x (Kκ N))
    divides-power F zero-at-N = det Qm , (begin
      y ^ n                                             ≈⟨ P.sym (det-scalar {n} y) ⟩
      det {n} (λ i j → y P.* MP.I i j)                      ≈⟨ det-cong {M = λ i j → y P.* MP.I i j} {N = HP.horner (L.map τ F) Z} (ℙ.sym (scalar-horner F)) ⟩
      det {n} (HP.horner (L.map τ F) Z)                     ≈⟨ det-cong {M = HP.horner (L.map τ F) Z} {N = HP.horner (L.map τ F) (ℙ._+_ W D)} (HP.horner-cong τ τ (λ _ → ℙ.refl) Z≋W+D F) ⟩
      det {n} (HP.horner (L.map τ F) (ℙ._+_ W D))           ≈⟨ det-cong {M = HP.horner (L.map τ F) (ℙ._+_ W D)} {N = ℙ._+_ (HP.horner (L.map τ F) W) (D MP.· Qm)} (HP.shift-horner W D wd (L.map τ F)) ⟩
      det {n} (ℙ._+_ (HP.horner (L.map τ F) W) (D MP.· Qm)) ≈⟨ det-cong {M = ℙ._+_ (HP.horner (L.map τ F) W) (D MP.· Qm)} {N = D MP.· Qm} (ℙ.trans (ℙ.+-congʳ at-W) (ℙ.+-identityˡ (D MP.· Qm))) ⟩
      det {n} (D MP.· Qm)                                   ≈⟨ det-mul D Qm ⟩
      det D P.* det Qm                                  ≈⟨ P.*-comm (det D) (det Qm) ⟩
      det Qm P.* det D                                  ∎)
      where
      open import Relation.Binary.Reasoning.Setoid P.setoid
      y = eval (L.map κ F) x
      Qm = HP.quotient W D wd (L.map τ F)
      at-W : HP.horner (L.map τ F) W MP.≋ MP.O
      at-W = ℙ.trans (HP.horner-cong τ (Kκ ∘ σ) Kκ-σ ℙ.refl F)
        (ℙ.trans (horner-hom 𝔹 ℙ Kκ Kκ-+ Kκ-* (λ _ _ → κ.0#-homo) σ N F)
        (λ i j → P.trans (κ.⟦⟧-cong (zero-at-N i j)) κ.0#-homo))
