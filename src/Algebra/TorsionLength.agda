{-# OPTIONS --safe --without-K #-}
-- Length of the π-primary torsion of a finitely presented module, from any Smith form.
--
-- Let A be an m × n matrix over a Euclidean domain R with a uniformizer π, presenting coker A = Rⁿ/row(A).
-- Its Smith form has nonzero pivots d₀ ∥ … ∥ d_{r−1} and zeros after them, so
--   coker A ≅ R/d₀ ⊕ … ⊕ R/d_{r−1} ⊕ R^{n−r}.
-- `rank` is r and `torsion-length` is v(d₀) + … + v(d_{r−1}), the length of the π-primary torsion of coker A.
-- When r = n this is the full-rank length of `Algebra.SmithLocalLength`.
--
-- Method. A full-row-rank factorization of A is a matrix Q·T with the same row span as A, where Q is square of
-- size s with det Q ≠ 0 and T has a right inverse. Every matrix has one (`factorization`), and any one of them
-- computes both invariants (`factored`):
--   rank = s,   torsion-length = v(det Q).
-- Reason: the s × s minors of A are multiples of det Q and generate it, so det Q is the s-th determinantal
-- divisor d₀⋯d_{s−1} up to a unit, and the (s+1)-st divisor of a matrix with s rows is 0.
-- Consequences: both numbers depend only on the row span (`same-span`); a matrix with n columns whose row span
-- contains d·I, d ≠ 0, has rank n (`torsion-full-rank`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7 (Theorems 7.7–7.9); Ch. XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.TorsionLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.Equivalence R using (Equivalent; Invertible; left-factor; right-factor; left-invertible; right-invertible; certificate; inverse; left; right)
open import Matrix.Corner R using (corner; corner-·; corner-cong; corner-I)
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.Determinant.Block R using (det-block)
open import Matrix.RowSpanOrder R
open import Freyd.RelativeImage R using (Through)
import Algebra.EuclideanSmith R E M as S
open S using (Smith; Result; _∥_)
open import Algebra.SmithDivisors R using (factor; product; prefix; Divides; transport; module Divisors)
open import Algebra.SmithPresentation R E M using (greatest; monotone)
open import Algebra.SmithDeterminantValuation R E M using (zero-pivot; ∥-zero)
open import Algebra.SmithExponentSequence R using (product-factor-nz)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; *-nz)
open import Algebra.SmithLocalExponents R using (vsum; product-nz; valuation-product; exponent-assoc)

private variable a b m n s : ℕ

------------------------------------------------------------------------
-- The rank of a Smith form

form-rank : {A : Matrix m n} → Smith A → ℕ
form-rank (S.no-rows _) = 0
form-rank (S.no-cols _) = 0
form-rank (S.zeros _ _) = 0
form-rank (S.pivot _ _ _ _ _ s) = suc (form-rank s)

form-nz : {A : Matrix m n} (s : Smith A) → ∀ i → i < form-rank s → ¬ (factor s i ≈ 0#)
form-nz (S.pivot _ _ nz _ _ s) zero lt = nz
form-nz (S.pivot _ _ nz _ _ s) (suc i) (s≤s lt) = form-nz s i lt

form-zero : {A : Matrix m n} (s : Smith A) → ∀ i → form-rank s ≤ i → factor s i ≈ 0#
form-zero (S.no-rows _) i le = refl
form-zero (S.no-cols _) i le = refl
form-zero (S.zeros _ _) i le = refl
form-zero (S.pivot _ _ _ _ _ s) (suc i) (s≤s le) = form-zero s i le

form-≤-rows : {A : Matrix m n} (s : Smith A) → form-rank s ≤ m
form-≤-rows (S.no-rows _) = z≤n
form-≤-rows (S.no-cols _) = z≤n
form-≤-rows (S.zeros _ _) = z≤n
form-≤-rows (S.pivot _ _ _ _ _ s) = s≤s (form-≤-rows s)

form-≤-columns : {A : Matrix m n} (s : Smith A) → form-rank s ≤ n
form-≤-columns (S.no-rows _) = z≤n
form-≤-columns (S.no-cols _) = z≤n
form-≤-columns (S.zeros _ _) = z≤n
form-≤-columns (S.pivot _ _ _ _ _ s) = s≤s (form-≤-columns s)

rank : {A : Matrix m n} → Result A → ℕ
rank r = form-rank (Result.normal r)

pivots-nz : {A : Matrix m n} (r : Result A) → ∀ i → i < rank r → ¬ (factor (Result.normal r) i ≈ 0#)
pivots-nz r = form-nz (Result.normal r)

prefix-zero : {A : Matrix m n} (r : Result A) → ∀ k → rank r < k → prefix (Result.normal r) k ≈ 0#
prefix-zero r k lt = zero-pivot k (factor (Result.normal r)) (rank r) lt (form-zero (Result.normal r) (rank r) NP.≤-refl)

rank-lower : {A : Matrix m n} (r : Result A) → ∀ k → ¬ (prefix (Result.normal r) k ≈ 0#) → k ≤ rank r
rank-lower r k nz = NP.≮⇒≥ (λ lt → nz (prefix-zero r k lt))

module _ (U : Uniformizer) where
  open Uniformizer U using (integral)

  -- The length of the π-primary torsion of coker A.
  torsion-length : {A : Matrix m n} → Result A → ℕ
  torsion-length r = vsum U (factor (Result.normal r)) (rank r) (pivots-nz r)

  1≉0 : ¬ (1# ≈ 0#)
  1≉0 = product-nz U (λ _ → 1#) 0 (λ _ ())

  rank-upper : {A : Matrix m n} (r : Result A) → ∀ k → prefix (Result.normal r) (suc k) ≈ 0# → rank r ≤ k
  rank-upper r k z = NP.≮⇒≥ (λ lt → product-nz U (factor (Result.normal r)) (suc k)
    (λ i i<k → pivots-nz r i (NP.<-≤-trans i<k lt)) z)

------------------------------------------------------------------------
-- Full-row-rank factorizations

  record Factorization (A : Matrix m n) (s : ℕ) : Set (c ⊔ ℓ) where
    field
      Q : Matrix s s
      T : Matrix s n
      section : Matrix n s
      split : T · section ≋ I
      nonzero : ¬ (det Q ≈ 0#)
      into : Through A (Q · T)
      onto : Through (Q · T) A

    cancel : ∀ {k} {X Y : Matrix k s} → X · (Q · T) ≋ Y · (Q · T) → X ≋ Y
    cancel = Cancellation.cancel-right integral Q T section split nonzero

  open Factorization

  -- A factorization depends only on the row span.
  respan : {A : Matrix a n} {B : Matrix b n} → Through A B → Through B A → Factorization A s → Factorization B s
  respan f g F = record { Q = Q F ; T = T F ; section = section F ; split = split F ; nonzero = nonzero F
    ; into = through-trans g (into F) ; onto = through-trans (onto F) f }

  private
    det-empty : (X : Matrix 0 0) → det X ≈ 1#
    det-empty X = trans (det-cong {0} {X} {I} (λ ())) (det-identity 0)

    empty : {A : Matrix m n} → A ≋ O → Factorization A 0
    empty {m = m} {n} {A} z = record { Q = I ; T = T₀ ; section = λ _ () ; split = λ ()
      ; nonzero = λ e → 1≉0 (trans (sym (det-empty I)) e)
      ; into = (λ ()) , (λ ()) ; onto = (λ _ ()) , (λ i j → sym (z i j)) }
      where
      T₀ : Matrix 0 n
      T₀ ()

    of-form : {A : Matrix m n} (s : Smith A) → Factorization A (form-rank s)
    of-form (S.no-rows A) = empty (λ ())
    of-form (S.no-cols A) = empty (λ _ ())
    of-form (S.zeros A z) = empty z
    of-form (S.pivot {A = A} d D nz e dv s) = record
      { Q = corner d (Q F) ; T = corner 1# (T F) ; section = corner 1# (section F)
      ; split = ≋-trans (corner-· 1# 1# (T F) (section F)) (≋-trans (corner-cong (*-identityˡ 1#) (split F)) corner-I)
      ; nonzero = λ z → *-nz U nz (nonzero F) (trans (sym (det-block (corner d (Q F)) (λ _ → refl))) z)
      ; into = through-trans {A = A} {dD} {QT′} (through-equal A dD e)
          (through-trans {A = dD} {dF} {QT′} (lift (into F)) (through-equal dF QT′ (≋-sym QT)))
      ; onto = through-trans {A = QT′} {dF} {A} (through-equal QT′ dF QT)
          (through-trans {A = dF} {dD} {A} (lift (onto F)) (through-equal dD A (≋-sym e)))
      }
      where
      F = of-form s
      dD = corner d D
      dF = corner d (Q F · T F)
      QT′ = corner d (Q F) · corner 1# (T F)
      QT : QT′ ≋ dF
      QT = ≋-trans (corner-· d 1# (Q F) (T F)) (corner-cong (*-identityʳ d) ≋-refl)
      lift : ∀ {a b n} {X : Matrix a n} {Y : Matrix b n} → Through X Y → Through (corner d X) (corner d Y)
      lift {X = X} (V , f) = corner 1# V , ≋-trans (corner-· 1# d V X) (corner-cong (*-identityˡ d) f)

  -- Every matrix has a full-row-rank factorization of size its rank.
  factorization : {A : Matrix m n} (r : Result A) → Factorization A (rank r)
  factorization {A = A} r = record
    { Q = Q F ; T = T F · V⁻ ; section = V · section F
    ; split = ≋-trans (·-assoc (T F) V⁻ (V · section F)) (≋-trans (·-cong {A = T F} ≋-refl
        (≋-trans (≋-sym (·-assoc V⁻ V (section F))) (≋-trans (·-cong {B = section F} (left v) ≋-refl) (·-identityˡ (section F)))))
        (split F))
    ; nonzero = nonzero F
    ; into = through-trans to-D (through-cong (·-assoc (Q F) (T F) V⁻) (through-right V⁻ (into F)))
    ; onto = through-trans (through-cong (≋-sym (·-assoc (Q F) (T F) V⁻)) through-refl) (through-trans (through-right V⁻ (onto F)) from-D)
    }
    where
    F = of-form (Result.normal r)
    D = Result.D r
    e = Result.equivalent r
    L = left-factor e
    V = right-factor e
    v = right-invertible e
    V⁻ = inverse v
    L⁻ = inverse (left-invertible e)
    LA : L · A ≋ D · V⁻
    LA = ≋-trans (≋-sym (≋-trans (·-assoc (L · A) V V⁻) (≋-trans (·-cong {A = L · A} ≋-refl (right v)) (·-identityʳ (L · A)))))
      (·-cong {B = V⁻} (certificate e) ≋-refl)
    to-D : Through A (D · V⁻)
    to-D = L , LA
    from-D : Through (D · V⁻) A
    from-D = L⁻ , ≋-trans (·-cong {A = L⁻} ≋-refl (≋-sym LA)) (≋-trans (≋-sym (·-assoc L⁻ L A))
      (≋-trans (·-cong {B = A} (left (left-invertible e)) ≋-refl) (·-identityˡ A)))

------------------------------------------------------------------------
-- A factorization computes the rank and the length

  module _ {A : Matrix m n} (r : Result A) (F : Factorization A s) where
    private
      N = Result.normal r
      C = Q F · T F
      V = proj₁ (into F)
      W = proj₁ (onto F)

      divisor-∥ : prefix N s ∥ det (Q F)
      divisor-∥ = S.∥-cong (det-cong (≋-trans (≋-sym (·-assoc V A (section F)))
        (≋-trans (·-cong {B = section F} (proj₂ (into F)) ≋-refl) (≋-trans (·-assoc (Q F) (T F) (section F))
          (≋-trans (·-cong {A = Q F} ≋-refl (split F)) (·-identityʳ (Q F)))))))
        (transport {A = A} (Divisors.divides r s) V (section F))

      ∥-divisor : det (Q F) ∥ prefix N s
      ∥-divisor = greatest r s (det (Q F)) λ i j →
        let Wᵢ = λ u → W (i u) ; Tⱼ = λ l v → T F l (j v) in
        S.∥-cong (trans (sym (trans (det-mul Wᵢ (Q F · Tⱼ)) (*-congˡ (det-mul (Q F) Tⱼ))))
            (det-cong (λ u v → proj₂ (onto F) (i u) (j v))))
          (S.∥-mulˡ (det Wᵢ) (S.∥-mulʳ (det Tⱼ) S.∥-refl))

      prefix-nz : ¬ (prefix N s ≈ 0#)
      prefix-nz z = nonzero F (∥-zero divisor-∥ z)

      next-zero : prefix N (suc s) ≈ 0#
      next-zero = ∥-zero (monotone t r (onto F) (suc s)) (prefix-zero t (suc s) (s≤s (form-≤-rows (Result.normal t))))
        where t = S.smith C

    factored-rank : rank r P.≡ s
    factored-rank = NP.≤-antisym (rank-upper r s next-zero) (rank-lower r s prefix-nz)

    factored-length : torsion-length r P.≡ valuation U (det (Q F)) (nonzero F)
    factored-length = go (rank r) factored-rank (pivots-nz r)
      where
      go : ∀ k → k P.≡ s → (nz : ∀ i → i < k → ¬ (factor N i ≈ 0#)) →
        vsum U (factor N) k nz P.≡ valuation U (det (Q F)) (nonzero F)
      go k P.refl nz = P.trans (P.sym (valuation-product U (factor N) k nz))
        (exponent-assoc U (product-nz U (factor N) k nz) (nonzero F) divisor-∥ ∥-divisor)

  -- Rank and torsion length are invariants of the presented module.
  module _ {A : Matrix a n} {B : Matrix b n} (r : Result A) (t : Result B) (f : Through A B) (g : Through B A) where
    private
      F = factorization r
      G = respan f g F

    same-span-rank : rank r P.≡ rank t
    same-span-rank = P.sym (factored-rank t G)

    same-span-length : torsion-length r P.≡ torsion-length t
    same-span-length = P.trans (factored-length r F) (P.sym (factored-length t G))

------------------------------------------------------------------------
-- Torsion cokernels

  -- If d·Rⁿ ⊆ row(A) with d ≠ 0, then A has rank n.
  torsion-full-rank : {A : Matrix m n} (r : Result A) → ∀ {d} → ¬ (d ≈ 0#) → Through A (scalar {n} d) → rank r P.≡ n
  torsion-full-rank {n = n} {A} r {d} nz (V , f) =
    NP.≤-antisym (form-≤-columns (Result.normal r)) (rank-lower r n (λ z → power n (∥-zero divides z)))
    where
    divides : prefix (Result.normal r) n ∥ det (scalar {n} d)
    divides = S.∥-cong (det-cong (≋-trans (≋-sym (·-assoc V A I)) (≋-trans (·-identityʳ (V · A)) f)))
      (transport {A = A} (Divisors.divides r n) V I)
    power : ∀ n → ¬ (det (scalar {n} d) ≈ 0#)
    power zero z = 1≉0 (trans (sym (det-empty (scalar {0} d))) z)
    power (suc n) z = *-nz U nz (power n) (trans (sym (trans (det-block (scalar {suc n} d) (λ _ → zeroʳ d))
      (*-congʳ (*-identityʳ d)))) z)

  -- A square presentation of a torsion cokernel.
  record Square (A : Matrix m n) : Set (c ⊔ ℓ) where
    field
      matrix : Matrix n n
      nonsingular : ¬ (det matrix ≈ 0#)
      to : Through A matrix
      from : Through matrix A

  square : {A : Matrix m n} (r : Result A) → rank r P.≡ n → Square A
  square {n = n} {A} r full = go (P.subst (Factorization A) full (factorization r))
    where
    go : Factorization A n → Square A
    go F = record { matrix = Q F · T F ; to = into F ; from = onto F
      ; nonsingular = λ z → *-nz U (nonzero F) right-nz (trans (sym (det-mul (Q F) (T F))) z) }
      where
      right-nz : ¬ (det (T F) ≈ 0#)
      right-nz z = 1≉0 (trans (sym (det-identity n)) (trans (sym (det-cong (split F)))
        (trans (det-mul (T F) (section F)) (trans (*-congʳ z) (zeroˡ _)))))

  square-length : {A : Matrix m n} (r : Result A) (Sq : Square A) →
    torsion-length r P.≡ valuation U (det (Square.matrix Sq)) (Square.nonsingular Sq)
  square-length r Sq = factored-length r record
    { Q = Square.matrix Sq ; T = I ; section = I ; split = ·-identityˡ I ; nonzero = Square.nonsingular Sq
    ; into = through-cong (≋-sym (·-identityʳ _)) (Square.to Sq)
    ; onto = through-trans (through-cong (·-identityʳ _) through-refl) (Square.from Sq) }

  -- A torsion cokernel is killed by a nonzero scalar.
  full-rank-torsion : {A : Matrix m n} (r : Result A) → rank r P.≡ n → ∃ λ d → ¬ (d ≈ 0#) × Through A (scalar {n} d)
  full-rank-torsion r full = det (Square.matrix Sq) , Square.nonsingular Sq ,
    through-trans (Square.to Sq) (adjugate-through (Square.matrix Sq))
    where Sq = square r full
