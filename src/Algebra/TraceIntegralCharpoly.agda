{-# OPTIONS --safe --without-K #-}
-- The second coefficient of a characteristic polynomial is minus the trace.
--
-- Notation of `Algebra.IntegralPolynomial`: φ : R → B, x ∈ B, `Pol k y` says that y = Σ_{i<k} φ(cᵢ)xⁱ, and
-- `shift C = x·I − φ(C)`. Results:
--   * `det-pol-row`: if one row of an (n+1) × (n+1) matrix has entries in Pol 1 and the other entries are in Pol 2,
--     its determinant is in Pol (n+1) (degree ≤ n, one less than for `det-pol`);
--   * `det-trace`: det(x·I − φ(C)) − x^{n+1} + φ(tr C)·xⁿ ∈ Pol n for C of size n + 1. Over B[X] with x = X, this
--     says χ_C = X^{n+1} − (tr C)Xⁿ + (lower terms).
-- Proof of both by expansion along the first row (`Matrix.LaplaceFirstRow.det-first-row`). In `det-trace` the
-- diagonal term (x − C₀₀)·det(x·I − C′) carries the trace by induction; the other minors keep one row without x,
-- so `det-pol-row` bounds them.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter XIV, §3. Lean: Mathlib
--   `Matrix.trace_eq_neg_charpoly_coeff` (Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.TraceIntegralCharpoly {a b ℓa ℓb} (R : CommutativeRing a ℓa) (B : CommutativeRing b ℓb)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing B) φ)
  (x : CommutativeRing.Carrier B) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ; punchIn)
open import Data.Product.Base using (_,_)
import Data.Nat.Properties
private
  module R = CommutativeRing R
open CommutativeRing B
open IsRingHomomorphism hom
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid as RS
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.Determinant B using (det; det-identity)
open import Matrix.LaplaceFirstRow B using (ep; minor; det-first-row)
open import Algebra.IntegralPolynomial R B φ hom x
open import Ring.IntegerSolver B using (solve; _:=_; _:+_; _:*_; :-_; _:-_)

-- tr C = Σᵢ Cᵢᵢ.
tr : ∀ {n} → (Fin n → Fin n → R.Carrier) → R.Carrier
tr {n} C = RS.sum {n} (λ i → C i i)

det-pol-row : ∀ {n} (N : Matrix (suc n) (suc n)) (r : Fin (suc n)) → (∀ j → Pol 1 (N r j)) →
  (∀ i j → Pol 2 (N i j)) → Pol (suc n) (det N)
det-pol-row {n} N Fin.zero hr h = pol-resp (sym (det-first-row N))
  (pol-sum _ λ c → pol-ep (toℕ c) (pol-mul {0} {n} (hr c) (det-pol (minor c N) (λ i j → h _ _))))
det-pol-row {suc n} N (Fin.suc r) hr h = pol-resp (sym (det-first-row N))
  (pol-sum _ λ c → pol-ep (toℕ c) (pol-mul {1} {n} (h Fin.zero c)
    (det-pol-row (minor c N) r (λ j → hr (punchIn c j)) (λ i j → h _ _))))

private
  I-punchIn : ∀ {n} (i : Fin (suc n)) (j : Fin n) → I i (punchIn i j) ≈ 0#
  I-punchIn Fin.zero j = refl
  I-punchIn (Fin.suc i) Fin.zero = refl
  I-punchIn (Fin.suc i) (Fin.suc j) = I-punchIn i j

  -- An off-diagonal entry of x·I − φ(C) is a constant.
  off-pol : ∀ {n} (C : Fin (suc n) → Fin (suc n) → R.Carrier) (i : Fin (suc n)) (j : Fin n) →
    Pol 1 (shift C i (punchIn i j))
  off-pol C i j = pol-resp (trans (-‿homo _) (trans (sym (+-identityˡ _))
    (+-congʳ (sym (trans (*-congˡ (I-punchIn i j)) (zeroʳ x)))))) (pol-const (R.- C i (punchIn i j)))

det-trace : ∀ {n} (C : Fin (suc n) → Fin (suc n) → R.Carrier) →
  Pol n (det (shift C) - xpow (suc n) + φ (tr C) * xpow n)
det-trace {zero} C = pol-resp (sym (begin
    det M - x * 1# + φ (C₀₀ R.+ R.0#) * 1#
      ≈⟨ +-cong (+-congʳ (trans (det-first-row M) (+-identityʳ _))) (*-congʳ (trans (+-homo _ _) (+-congˡ 0#-homo))) ⟩
    1# * (M Fin.zero Fin.zero * det (minor Fin.zero M)) - x * 1# + (φ C₀₀ + 0#) * 1#
      ≈⟨ +-congʳ (+-congʳ (*-congˡ (*-congˡ (det-identity 0)))) ⟩
    1# * ((x * 1# + - φ C₀₀) * 1#) - x * 1# + (φ C₀₀ + 0#) * 1#
      ≈⟨ solve 2 (λ x c → con′ :* ((x :* con′ :+ :- c) :* con′) :- x :* con′ :+ (c :+ con0) :* con′ := con0) refl x (φ C₀₀) ⟩
    0# ∎)) (pol-zero 0)
  where
  open import Ring.IntegerSolver B using (con)
  open import Data.Integer.Base using (+_)
  con′ = con (+ 1)
  con0 = con (+ 0)
  M = shift C
  C₀₀ = C Fin.zero Fin.zero
det-trace {suc n} C with det-trace (λ i j → C (Fin.suc i) (Fin.suc j))
... | ih = pol-resp eq (pol-add (pol-add (pol-add (pol-x ih) (pol-scale (C₀₀ R.* t) (pol-xpow n)))
    (pol-scale (R.- C₀₀) (pol-≤ (Data.Nat.Properties.n≤1+n n) ih))) (pol-sum rest (λ c → pol-ep (toℕ (Fin.suc c))
      (pol-mul {0} {n} (off-pol C Fin.zero c) (det-pol-row (minor (Fin.suc c) M) c (off-pol C (Fin.suc c))
        (λ i j → shift-pol C _ _))))))
  where
  M = shift C
  C₀₀ = C Fin.zero Fin.zero
  t = tr (λ i j → C (Fin.suc i) (Fin.suc j))
  D₀ = det (minor Fin.zero M)
  V = D₀ - xpow (suc n) + φ t * xpow n
  rest : Fin (suc n) → Carrier
  rest c = ep (toℕ (Fin.suc c)) * (M Fin.zero (Fin.suc c) * det (minor (Fin.suc c) M))
  eq : x * V + φ (C₀₀ R.* t) * xpow n + φ (R.- C₀₀) * V + sum rest ≈
       det M - xpow (suc (suc n)) + φ (tr C) * xpow (suc n)
  eq = begin
    x * V + φ (C₀₀ R.* t) * xpow n + φ (R.- C₀₀) * V + sum rest
      ≈⟨ +-congʳ (+-cong (+-congˡ (*-congʳ (*-homo C₀₀ t))) (*-congʳ (-‿homo C₀₀))) ⟩
    x * V + φ C₀₀ * φ t * xpow n + - φ C₀₀ * V + sum rest
      ≈⟨ solve 6 (λ x c t D p s → x :* (D :- x :* p :+ t :* p) :+ c :* t :* p :+ (:- c) :* (D :- x :* p :+ t :* p) :+ s
                  := (con (+ 1) :* ((x :* con (+ 1) :+ :- c) :* D) :+ s) :- x :* (x :* p) :+ (c :+ t) :* (x :* p))
           refl x (φ C₀₀) (φ t) D₀ (xpow n) (sum rest) ⟩
    (ep 0 * (M Fin.zero Fin.zero * D₀) + sum rest) - xpow (suc (suc n)) + (φ C₀₀ + φ t) * xpow (suc n)
      ≈⟨ +-cong (+-congʳ (sym (det-first-row M))) (*-congʳ (sym (+-homo C₀₀ t))) ⟩
    det M - xpow (suc (suc n)) + φ (tr C) * xpow (suc n) ∎
    where
    open import Ring.IntegerSolver B using (con)
    open import Data.Integer.Base using (+_)
