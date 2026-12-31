{-# OPTIONS --safe --without-K #-}
-- Characteristic polynomials of matrices that are integral over R have integral coefficients.
--
-- Let φ : R → B be a homomorphism of commutative rings, N an n × n matrix over B and f ∈ R[X] monic with f(N) = 0.
-- Then:
--   * `charpoly-integral`: det(X·I − N) = monic c with every cᵢ integral over R;
--   * `det-integral`: det N is integral over R;
--   * `trace-integral`: tr N is integral over R.
-- Proof. det(X·I − N) divides fⁿ (`Algebra.NormIntegralCharpoly`), so its coefficients are integral by Kronecker's
-- theorem (`Algebra.KroneckerIntegral`). det N = (−1)ⁿ·χ(0) and tr N = −c_{n−1} (`Algebra.TraceIntegralCharpoly`).
-- For a ∈ A, A finite free over B, take N = M a, the matrix of multiplication by a: then N(a) and Tr(a) of
-- `Algebra.FiniteFree` are integral over R whenever a is.
-- References: H. Lombardi, C. Quitté, Commutative Algebra: Constructive Methods, Springer, 2015, Chapter III, §3,
--   arXiv:1605.04832; Lean: TauCeti `Matrix.isIntegral_charpoly_coeff`
--   (TauCeti/LinearAlgebra/Matrix/Charpoly/IsIntegral.lean), Mathlib `Algebra.isIntegral_norm`,
--   `Algebra.isIntegral_trace` (which use a splitting field).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.NormIntegral {a b ℓa ℓb} (R : CommutativeRing a ℓa) (B : CommutativeRing b ℓb)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing B) φ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; fromℕ)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate; toList)
open import Data.List.Base as L using (List; []; _∷_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Function.Base using (_∘_)
import Algebra.Properties.Semiring.Exp
import Matrix.Base
import Matrix.SquareRing
import Matrix.Determinant
import Polynomial.ListRing
import Polynomial.Multivariate
import Reduction.MonicSemantics
import Algebra.IntegralPolynomial
import Algebra.IntegralElement
import Algebra.IntegralClosure
import Algebra.NormIntegralCharpoly
import Algebra.TraceIntegralCharpoly
import Algebra.KroneckerIntegral
open import Algebra.FreeAlgebraNormBlock using (module Evaluation)
private
  module R = CommutativeRing R
  module B = CommutativeRing B
open Polynomial.ListRing B using (Poly; _≈ₚ_; _+ₚ_; _*ₚ_; -ₚ_; const; X; polyRing; coeff; coeffs; at; eval)
private
  module PB = Polynomial.ListRing B
  module P = CommutativeRing polyRing
  module C = IsRingHomomorphism (Polynomial.Multivariate.const-hom B B)
  module MB = Matrix.Base B.semiring
  module MP = Matrix.Base P.semiring
  module IP = Algebra.IntegralPolynomial B polyRing const (Polynomial.Multivariate.const-hom B B) X
  module NC = Algebra.NormIntegralCharpoly B
  module TC = Algebra.TraceIntegralCharpoly B polyRing const (Polynomial.Multivariate.const-hom B B) X
  open Algebra.Properties.Semiring.Exp P.semiring using (_^_)
  module ℙ = Polynomial.ListRing polyRing
open Reduction.MonicSemantics B using (monic)
open Matrix.Determinant B using (det; det-cong; det-row-scale; ∏)
open Algebra.IntegralElement R B φ hom using (Integral)
open Algebra.IntegralClosure R B φ hom using (integral-+; integral-*; integral-neg; integral-φ; integral-resp)

private
  -- Lists and polynomials in X.
  value-list : ∀ {k} (c : Fin k → B.Carrier) → IP.value c ≈ₚ toList (tabulate c)
  value-list {zero} c = PB.≈-refl
  value-list {suc k} c = P.trans (P.+-congˡ {const (c zero)} (P.*-congˡ {X} (value-list (c ∘ suc))))
    (P.sym (PB.cons-decompose (c zero) (toList (tabulate (c ∘ suc)))))

  monic-split : ∀ {k} (v : Vec B.Carrier k) → monic v ≈ₚ toList v +ₚ IP.xpow k
  monic-split [] = PB.≈-refl
  monic-split {suc k} (u ∷ v) = P.trans (PB.cons-cong B.refl (monic-split v)) (coeffs λ
    { zero → B.trans (B.sym (B.+-identityʳ u)) (B.sym (PB.coeff-+ (u ∷ toList v) (X *ₚ IP.xpow k) 0 |> λ e → B.trans e (B.+-congˡ (at (PB.X-shift (IP.xpow k)) 0))))
    ; (suc n) → B.sym (B.trans (PB.coeff-+ (u ∷ toList v) (X *ₚ IP.xpow k) (suc n))
        (B.trans (B.+-congˡ (at (PB.X-shift (IP.xpow k)) (suc n))) (B.sym (PB.coeff-+ (toList v) (IP.xpow k) n)))) })
    where
    _|>_ : ∀ {ℓ ℓ′} {A : Set ℓ} {Bt : Set ℓ′} → A → (A → Bt) → Bt
    e |> f = f e

  -- Evaluating the constant image of F at X gives F.
  eval-X : ∀ F → ℙ.eval (L.map const F) X ≈ₚ F
  eval-X [] = PB.≈-refl
  eval-X (u ∷ F) = P.trans (P.+-congˡ {const u} (P.*-congˡ {X} (eval-X F))) (P.sym (PB.cons-decompose u F))

  ^-cong : ∀ {u v} → u ≈ₚ v → ∀ n → u ^ n ≈ₚ v ^ n
  ^-cong h zero = PB.≈-refl
  ^-cong {u} {v} h (suc n) = P.*-cong {u} {v} {u ^ n} {v ^ n} h (^-cong h n)

  coeff-toList : ∀ {k} (v : Vec B.Carrier k) → coeff (toList v) k B.≈ B.0#
  coeff-toList [] = B.refl
  coeff-toList (u ∷ v) = coeff-toList v

  coeff-xpow-top : ∀ k → coeff (IP.xpow k) k B.≈ B.1#
  coeff-xpow-top zero = B.refl
  coeff-xpow-top (suc k) = B.trans (at (PB.X-shift (IP.xpow k)) (suc k)) (coeff-xpow-top k)

  coeff-xpow-below : ∀ k → coeff (IP.xpow (suc k)) k B.≈ B.0#
  coeff-xpow-below zero = at (PB.X-shift (IP.xpow 0)) 0
  coeff-xpow-below (suc k) = B.trans (at (PB.X-shift (IP.xpow (suc k))) (suc k)) (coeff-xpow-below k)

  coeff-monic-top : ∀ {k} (c : Vec B.Carrier (suc k)) → coeff (monic c) k B.≈ lookup c (fromℕ k)
  coeff-monic-top (u ∷ []) = B.refl
  coeff-monic-top (u ∷ w ∷ c) = coeff-monic-top (w ∷ c)

module _ {n : ℕ} (N : MB.Matrix n n) where

  -- χ_N = det(X·I − N).
  χ : Poly
  χ = Matrix.Determinant.det polyRing (IP.shift N)

  private
    mon = IP.det-monic N

  -- The lower coefficients of χ_N.
  c : Vec B.Carrier n
  c = tabulate (proj₁ mon)

  χ-monic : χ ≈ₚ monic c
  χ-monic = begin
    χ                                    ≈⟨ P.sym (P.trans (P.+-assoc χ (-ₚ IP.xpow n) (IP.xpow n))
                                              (P.trans (P.+-congˡ {χ} (P.-‿inverseˡ (IP.xpow n))) (P.+-identityʳ χ))) ⟩
    (χ +ₚ -ₚ IP.xpow n) +ₚ IP.xpow n       ≈⟨ P.+-congʳ {IP.xpow n} (proj₂ mon) ⟩
    IP.value (proj₁ mon) +ₚ IP.xpow n     ≈⟨ P.+-congʳ {IP.xpow n} (value-list (proj₁ mon)) ⟩
    toList c +ₚ IP.xpow n                 ≈⟨ P.sym (monic-split c) ⟩
    monic c                              ∎
    where open import Relation.Binary.Reasoning.Setoid P.setoid

  module _ {m} (d : Vec R.Carrier m)
    (root : MB._≋_ (NC.Horner.horner (Matrix.SquareRing.Mat B n) (L.map (NC.σ polyRing const (Polynomial.Multivariate.const-hom B B) X {n})
                     (L.map φ (Reduction.MonicSemantics.monic R d))) N) MB.O) where
    private
      F = L.map φ (Reduction.MonicSemantics.monic R d)
      dp = NC.divides-power polyRing const (Polynomial.Multivariate.const-hom B B) X N F root

    charpoly-integral : χ ≈ₚ monic c × (∀ i → Integral (lookup c i))
    charpoly-integral = χ-monic , Algebra.KroneckerIntegral.kronecker R B φ hom d n c (PB.divides (proj₁ dp) (begin
      F ^ n                                     ≈⟨ ^-cong (P.sym (eval-X F)) n ⟩
      ℙ.eval (L.map const F) X ^ n              ≈⟨ proj₂ dp ⟩
      proj₁ dp *ₚ χ                             ≈⟨ P.*-congˡ {proj₁ dp} χ-monic ⟩
      proj₁ dp *ₚ monic c                       ∎))
      where open import Relation.Binary.Reasoning.Setoid P.setoid

    private
      ic = proj₂ charpoly-integral

      eval-monic-integral : ∀ {k} (v : Vec B.Carrier k) → (∀ i → Integral (lookup v i)) → Integral (eval (monic v) B.0#)
      eval-monic-integral [] h = integral-resp (B.trans (Algebra.Morphism.Structures.IsRingHomomorphism.1#-homo hom)
        (B.sym (B.trans (B.+-congˡ (B.zeroˡ _)) (B.+-identityʳ _)))) (integral-φ R.1#)
      eval-monic-integral (u ∷ v) h = integral-resp (B.sym (B.trans (B.+-congˡ (B.zeroˡ _)) (B.+-identityʳ u))) (h zero)

      open Evaluation B using (det-eval)

      ∏-sq : ∀ k → ∏ {k} (λ _ → B.- B.1#) B.* ∏ {k} (λ _ → B.- B.1#) B.≈ B.1#
      ∏-sq zero = B.*-identityʳ B.1#
      ∏-sq (suc k) = B.trans (solve 1 (λ p → (:- con (+ 1) :* p) :* (:- con (+ 1) :* p) := p :* p) B.refl (∏ {k} (λ _ → B.- B.1#))) (∏-sq k)
        where
        open import Ring.IntegerSolver B using (solve; _:=_; _:*_; :-_; con)
        open import Data.Integer.Base using (+_)

      ∏-integral : ∀ k → Integral (∏ {k} (λ _ → B.- B.1#))
      ∏-integral zero = integral-resp (Algebra.Morphism.Structures.IsRingHomomorphism.1#-homo hom) (integral-φ R.1#)
      ∏-integral (suc k) = integral-* (integral-neg (∏-integral zero)) (∏-integral k)

      -- χ(0) = det(−N) = (−1)ⁿ det N.
      χ0 : eval χ B.0# B.≈ ∏ {n} (λ _ → B.- B.1#) B.* det N
      χ0 = B.trans (det-eval (IP.shift N) B.0#) (B.trans (det-cong {M = λ i j → eval (IP.shift N i j) B.0#}
        {N = λ i j → (B.- B.1#) B.* N i j} entry) (det-row-scale (λ _ → B.- B.1#) N))
        where
        entry : ∀ i j → eval (IP.shift N i j) B.0# B.≈ (B.- B.1#) B.* N i j
        entry i j = B.trans (PB.eval-+ (X *ₚ MP.I i j) (-ₚ const (N i j)) B.0#)
          (B.trans (B.+-cong (B.trans (PB.eval-* X (MP.I i j) B.0#) (B.trans (B.*-congʳ X0) (B.zeroˡ _)))
            (B.trans (PB.eval-neg (const (N i j)) B.0#) (B.-‿cong (PB.eval-const (N i j) B.0#))))
          (solve 1 (λ y → con (+ 0) :+ :- y := (:- con (+ 1)) :* y) B.refl (N i j)))
          where
          X0 : eval X B.0# B.≈ B.0#
          X0 = B.trans (B.+-identityˡ _) (B.zeroˡ _)
          open import Ring.IntegerSolver B using (solve; _:=_; _:+_; _:*_; :-_; con)
          open import Data.Integer.Base using (+_)

    det-integral : Integral (det N)
    det-integral = integral-resp (begin
      s B.* eval (monic c) B.0#      ≈⟨ B.*-congˡ (PB.eval-cong B.0# (P.sym (proj₁ charpoly-integral))) ⟩
      s B.* eval χ B.0#              ≈⟨ B.*-congˡ χ0 ⟩
      s B.* (s B.* det N)            ≈⟨ B.sym (B.*-assoc s s (det N)) ⟩
      (s B.* s) B.* det N            ≈⟨ B.*-congʳ (∏-sq n) ⟩
      B.1# B.* det N                 ≈⟨ B.*-identityˡ (det N) ⟩
      det N                          ∎)
      (integral-* (∏-integral n) (eval-monic-integral c ic))
      where
      open import Relation.Binary.Reasoning.Setoid B.setoid
      s = ∏ {n} (λ _ → B.- B.1#)

    trace-integral : Integral (TC.tr N)
    trace-integral = go n N c (proj₁ charpoly-integral) ic
      where
      open import Ring.IntegerSolver B using (solve; _:=_; _:+_; _:*_; :-_; con)
      open import Data.Integer.Base using (+_)
      go : ∀ n′ (N′ : MB.Matrix n′ n′) (c′ : Vec B.Carrier n′) → Matrix.Determinant.det polyRing (IP.shift N′) ≈ₚ monic c′ →
        (∀ i → Integral (lookup c′ i)) → Integral (TC.tr N′)
      go zero N′ c′ _ _ = integral-resp (Algebra.Morphism.Structures.IsRingHomomorphism.0#-homo hom) (integral-φ R.0#)
      go (suc k) N′ c′ χm h = integral-resp (B.trans (B.-‿cong (B.trans (B.sym (coeff-monic-top c′)) top)) inv)
          (integral-neg (h (fromℕ k)))
        where
        χ′ = Matrix.Determinant.det polyRing (IP.shift N′)
        t = TC.tr N′
        tp = TC.det-trace N′
        E = χ′ +ₚ -ₚ IP.xpow (suc k) +ₚ const t *ₚ IP.xpow k
        E0 : coeff E k B.≈ B.0#
        E0 = B.trans (at (proj₂ tp) k) (B.trans (at (value-list (proj₁ tp)) k) (coeff-toList (tabulate (proj₁ tp))))
        prod : coeff (const t *ₚ IP.xpow k) k B.≈ t
        prod = B.trans (at (P.*-comm (const t) (IP.xpow k)) k) (B.trans (at (PB.*-const (IP.xpow k) t) k)
          (B.trans (PB.coeff-· t (IP.xpow k) k) (B.trans (B.*-congˡ (coeff-xpow-top k)) (B.*-identityʳ t))))
        expand : coeff E k B.≈ coeff χ′ k B.+ B.- B.0# B.+ t
        expand = B.trans (PB.coeff-+ (χ′ +ₚ -ₚ IP.xpow (suc k)) (const t *ₚ IP.xpow k) k)
          (B.+-cong (B.trans (PB.coeff-+ χ′ (-ₚ IP.xpow (suc k)) k)
            (B.+-congˡ (B.trans (PB.coeff-neg (IP.xpow (suc k)) k) (B.-‿cong (coeff-xpow-below k))))) prod)
        -- coeff χ k = −t.
        top′ : coeff χ′ k B.≈ B.- t
        top′ = B.trans (solve 3 (λ u z s → u := (u :+ :- z :+ s) :+ (z :+ :- s)) B.refl (coeff χ′ k) B.0# t)
          (B.trans (B.+-cong (B.trans (B.sym expand) E0) (B.+-congʳ (B.refl {B.0#}))) (B.trans (B.+-identityˡ _)
            (solve 1 (λ s → con (+ 0) :+ :- s := :- s) B.refl t)))
        top : coeff (monic c′) k B.≈ B.- t
        top = B.trans (at (P.sym χm) k) top′
        inv : B.- (B.- t) B.≈ t
        inv = solve 1 (λ s → :- (:- s) := s) B.refl t
