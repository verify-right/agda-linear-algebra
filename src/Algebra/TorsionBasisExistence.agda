{-# OPTIONS --safe --without-K #-}
-- Existence of the rows that split a complex over the fraction field.
--
-- `exists`: if every homology module of X has finite length, then X has a `TorsionBasis`: rows Sᵢ in Xᵢ₊₁ such that
-- Δᵢ = [Sᵢ₊₁·d (i+1) ; Sᵢ] is square with det Δᵢ ≠ 0. `bounded` needs finite length only for i < N if Xᵢ₊₁ = 0 for i ≥ N.
-- `characteristic`: for such X with X₀ = 0, χ X N is the alternating sum of the v(det Δᵢ).
--
-- The ring is a Euclidean domain with a uniformizer and weak kernels. No other decision procedure is assumed: finite
-- length is an equation between natural numbers, and Sᵢ is read off a Smith form of d i.
--
-- Proof. A Smith form of A = d i gives S with S·A = Q·T, det Q ≠ 0, T right invertible, and row (Q·T) = row A
-- (`TorsionLength.factorization`). So the rows of S·A are independent and span row A.
--   * The rows of Δᵢ are independent: V·Δᵢ = 0 gives V₂·Sᵢ·d i = 0, so V₂ = 0, and then V₁·Sᵢ₊₁·d (i+1) = 0, so V₁ = 0.
--   * If c·ker (d i) ⊆ row (d (i+1)), then c·I is in row Δᵢ: write I = (I − W·Sᵢ) + W·Sᵢ with W·Sᵢ·d i = d i.
--   * If the rows of Δ are independent and V·Δ = c·I, c ≠ 0, then Δ·V = c·I, so Δ is square and det Δ ≠ 0 (`Square`).
-- Reference: J. Milnor, Whitehead torsion, Bull. Amer. Math. Soc. 72 (1966), 358–426, §3,
--   https://doi.org/10.1090/S0002-9904-1966-11484-2; S. Lang, Algebra, rev. 3rd ed., Ch. III, §7.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
import Algebra.UniformizerValuation
module Algebra.TorsionBasisExistence {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  (U : Algebra.UniformizerValuation.Uniformizer R)
  where

open CommutativeRing R using (semiring; _≈_; 0#; trans; sym; refl; +-assoc; +-congˡ; +-identityˡ; +-identityʳ; -‿inverseˡ;
  -‿cong; *-congˡ; zeroʳ)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (vcat; fin-cases)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.RowSpanOrder R
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong; ·-distribʳ-⊞; ·-distribˡ-⊞)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.Kernel R using (colL; colR; split-product)
open import Freyd.RelativeImage R using (Through)
open Freyd.Kernel.WeakKernel wk using (ker-fact)
import Algebra.EuclideanSmith R E M as S
open import Algebra.TorsionLength R E M
  using (rank; form-≤-rows; torsion-full-rank; module Factorization; factorization; module Square; square)
open import Algebra.HomologyLength R E M wk U
open import Algebra.EulerLength R E M wk U
open import Algebra.TorsionDeterminantLength R E M wk U
open Complex

Independent : ∀ {m n} → Matrix m n → Set (c ⊔ ℓ)
Independent {m} A = ∀ {q} (V : Matrix q m) → V · A ≋ O → V ≋ O

------------------------------------------------------------------------
-- Rows of the source on which a matrix is injective, with the same image up to torsion

module RowBasis {m n} (A : Matrix m n) where
  private
    module F = Factorization (factorization U (S.smith A))

  size : ℕ
  size = rank (S.smith A)

  rows : Matrix size m
  rows = proj₁ F.into

  independent : Independent (rows · A)
  independent V z = F.cancel {X = V} {O} (≋-trans (·-cong {A = V} ≋-refl (≋-sym (proj₂ F.into)))
    (≋-trans z (≋-sym (zero-· (F.Q · F.T)))))

  spans : Through (rows · A) A
  spans = through-trans {A = rows · A} {F.Q · F.T} {A} (through-equal (rows · A) (F.Q · F.T) (proj₂ F.into)) F.onto

------------------------------------------------------------------------
-- Independent rows whose span contains c·I form a nonsingular square matrix

module SquareRows {m n} (Δ : Matrix m n) (free : Independent Δ) {e} (nz : ¬ (e ≈ 0#)) (t : Through Δ (scalar {n} e)) where
  private
    V = proj₁ t

    -- (Δ·V)·Δ = e·Δ.
    ΔV : Δ · V ≋ scalar e
    ΔV = difference (free ((Δ · V) ⊞ negM (scalar e)) (≋-trans (·-distribʳ-⊞ (Δ · V) (negM (scalar e)) Δ)
      (≋-trans (⊞-cong same (negM-· (scalar e) Δ)) (⊞-neg (scalar e · Δ)))))
      where
      same : (Δ · V) · Δ ≋ scalar e · Δ
      same = ≋-trans (·-assoc Δ V Δ) (≋-trans (·-cong {A = Δ} ≋-refl (proj₂ t)) (≋-sym (scalar-central e Δ)))

    full : rank (S.smith Δ) P.≡ n
    full = torsion-full-rank U (S.smith Δ) nz t

  count : m P.≡ n
  count = NP.≤-antisym
    (P.subst (_≤ n) (torsion-full-rank U (S.smith V) nz (Δ , ΔV)) (form-≤-rows (S.Result.normal (S.smith V))))
    (P.subst (_≤ m) full (form-≤-rows (S.Result.normal (S.smith Δ))))

  nonsingular : (p : m P.≡ n) → ¬ (det-of p Δ ≈ 0#)
  nonsingular P.refl z = Sq.nonsingular (trans (sym (det-cong (proj₂ Sq.to)))
    (trans (det-mul (proj₁ Sq.to) Δ) (trans (*-congˡ z) (zeroʳ _))))
    where module Sq = Square (square U (S.smith Δ) full)

------------------------------------------------------------------------
-- One degree

module _ {a₊ a a₋ : ℕ} (d₊ : Matrix a₊ a) (d : Matrix a a₋) (dd : d₊ · d ≋ O) (H-torsion : Torsion d₊ (kernel d)) where
  private
    module B₊ = RowBasis d₊
    module B = RowBasis d
    S₊ = B₊.rows
    S₀ = B.rows
    Δ = vcat (S₊ · d₊) S₀
    e = proj₁ H-torsion

    free : Independent Δ
    free V z i = fin-cases B₊.size B.size (λ j → V i j ≈ 0#) (V₁-zero i) (V₂-zero i)
      where
      V₁ = colL {p = B₊.size} {B.size} V
      V₂ = colR {p = B₊.size} {B.size} V
      V₂-zero : V₂ ≋ O
      V₂-zero = B.independent V₂ (≋-trans (≋-sym (boundary S₊ S₀ d₊ d dd V)) (≋-trans (·-cong {B = d} z ≋-refl) (zero-· d)))
      V₁-zero : V₁ ≋ O
      V₁-zero = B₊.independent V₁ (≋-trans (≋-sym (≋-trans (split-product V (S₊ · d₊) S₀)
        (≋-trans (⊞-cong {A = V₁ · (S₊ · d₊)} ≋-refl (≋-trans (·-cong {B = S₀} V₂-zero ≋-refl) (zero-· S₀)))
          (λ i j → +-identityʳ _)))) z)

    -- I = X + W·S₀ with X·d = 0.
    W = proj₁ B.spans
    X = I ⊞ negM (W · S₀)
    X-cycles : X · d ≋ O
    X-cycles = ≋-trans (·-distribʳ-⊞ I (negM (W · S₀)) d) (≋-trans (⊞-cong (·-identityˡ d)
      (≋-trans (negM-· (W · S₀) d) (λ i j → -‿cong (trans (·-assoc W S₀ d i j) (proj₂ B.spans i j))))) (⊞-neg d))
    X-torsion : Torsion d₊ X
    X-torsion = torsion-sub {A = d₊} {kernel d} {X} (ker-fact d X X-cycles) H-torsion

    contains : Through Δ (scalar {a} e)
    contains = through-cong {A = Δ} {(scalar e · X) ⊞ (scalar e · (W · S₀))} {scalar e}
      (≋-trans (≋-sym (·-distribˡ-⊞ (scalar e) X (W · S₀))) (≋-trans (·-cong {A = scalar e} ≋-refl
        (λ i j → trans (+-assoc _ _ _) (trans (+-congˡ (-‿inverseˡ _)) (+-identityʳ _)))) (·-identityʳ (scalar e))))
      (through-⊞ {A = Δ} {scalar e · X} {scalar e · (W · S₀)}
        (through-trans {A = Δ} {S₊ · d₊} {scalar e · X} (through-top {A = Δ} {S₊ · d₊} {S₀} through-refl)
          (through-trans {A = S₊ · d₊} {d₊} {scalar e · X} B₊.spans (proj₂ (proj₂ X-torsion))))
        (through-left {A = Δ} {W · S₀} (scalar e) (through-left {A = Δ} {S₀} W
          (through-bottom {A = Δ} {S₊ · d₊} {S₀} through-refl))))

  module Degree = SquareRows Δ free (proj₁ (proj₂ H-torsion)) contains

------------------------------------------------------------------------
-- The whole complex

exists : (X : Complex) → (∀ i → FiniteLength X i) → TorsionBasis X
exists X fin = record
  { size = λ i → RowBasis.size (d X i)
  ; rows = λ i → RowBasis.rows (d X i)
  ; count = λ i → Degree.count (d X (suc i)) (d X i) (d² X i) (torsion i)
  ; nonsingular = λ i → Degree.nonsingular (d X (suc i)) (d X i) (d² X i) (torsion i)
      (Degree.count (d X (suc i)) (d X i) (d² X i) (torsion i))
  }
  where
  torsion : ∀ i → Torsion (d X (suc i)) (kernel (d X i))
  torsion i = rank-torsion {A = d X (suc i)} {kernel (d X i)} (fin i)

module _ (X : Complex) (N : ℕ) (above : ∀ i → N ≤ i → dim X (suc i) P.≡ 0) (fin : ∀ i → i < N → FiniteLength X i) where

  bounded : TorsionBasis X
  bounded = exists X everywhere
    where
    everywhere : ∀ i → FiniteLength X i
    everywhere i with i NP.<? N
    ... | yes lt = fin i lt
    ... | no ge = zero-finite X i (above i (NP.≮⇒≥ ge))

  characteristic : dim X 0 P.≡ 0 → χ X N P.≡ alternating (TorsionBasis.exponent bounded) N
  characteristic bottom = determinants X bounded N bottom (above N NP.≤-refl) fin
