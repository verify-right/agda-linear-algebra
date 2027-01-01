{-# OPTIONS --safe --without-K #-}
-- Lengths of subquotients of free modules, and of homology.
--
-- Rows of A and K lie in Rⁿ. `relations A K` presents (row A + row K)/row A on the rows of K, and
-- ℓ is the length of the π-primary torsion of the cokernel of a matrix. `Torsion A K` says that one d ≠ 0 carries
-- row K into row A.
--   `split`            ℓ(A) = ℓ(relations A K) + ℓ([A ; K]) if Torsion A K (`TorsionLengthAdditivity.additive`);
--   `saturated-length` ℓ(A) = 0 if row A is the kernel of a matrix, since Rⁿ/row A is then torsion-free;
--   `homology-length`  if D·G = 0 and H = ker G/row D is torsion, then ℓ(H) = ℓ(D);
--   `base-change`      ℓ(A) = ℓ(B) if row A = row (B·Y) and Y has a right inverse.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
import Algebra.UniformizerValuation
module Algebra.HomologyLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  (U : Algebra.UniformizerValuation.Uniformizer R)
  where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (splitAt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (vcat; vcat-·; vcat-cong)
open import Matrix.RowSpanOrder R
open import Matrix.Determinant R using (det; det-mul; det-identity; det-cong)
open import Matrix.Adjugate R using (adj)
open import Freyd.RingBridge R using (zero-·)
open import Freyd.RelativeImage R using (Through; module Relative)
open Freyd.Kernel.WeakKernel wk using (ker; ker-zero; ker-fact)
import Algebra.EuclideanSmith R E M as S
open import Algebra.TorsionLength R E M
open import Algebra.TorsionLengthAdditivity R E M using (additive)
open import Algebra.UniformizerValuation R using (valuation; valuation-mul)
open Algebra.UniformizerValuation.Uniformizer U using (integral)
open import Algebra.SmithLocalExponents R using (exponent-cong)

private variable a b k m n p q : ℕ

-- ker G, by rows that span it.
kernel : (G : Matrix m n) → Matrix (proj₁ (ker G)) m
kernel G = proj₂ (ker G)

length : Matrix m n → ℕ
length A = torsion-length U (S.smith A)

length-span : {A : Matrix a n} {B : Matrix b n} → Through A B → Through B A → length A P.≡ length B
length-span {A = A} {B} = same-span-length U (S.smith A) (S.smith B)

------------------------------------------------------------------------
-- Subquotients

relations : (A : Matrix a n) (K : Matrix k n) → Matrix (Relative.generators wk A K) k
relations A K = Relative.preimage wk A K

Torsion : Matrix a n → Matrix k n → Set (c ⊔ ℓ)
Torsion A K = ∃ λ d → ¬ (d ≈ 0#) × Through A (scalar d · K)

-- Torsion A K holds exactly when the presentation has full rank.
torsion-rank : {A : Matrix a n} {K : Matrix k n} → Torsion A K → rank (S.smith (relations A K)) P.≡ k
torsion-rank {A = A} {K} (d , nz , t) =
  torsion-full-rank U (S.smith (relations A K)) nz (Relative.lift wk A K (scalar d) t)

rank-torsion : {A : Matrix a n} {K : Matrix k n} → rank (S.smith (relations A K)) P.≡ k → Torsion A K
rank-torsion {A = A} {K} full =
  let d , nz , t = full-rank-torsion U (S.smith (relations A K)) full
  in d , nz , Relative.realize wk A K (scalar d) t

torsion-sub : {A : Matrix a n} {K : Matrix k n} {L : Matrix p n} → Through K L → Torsion A K → Torsion A L
torsion-sub {A = A} {K} {L} (V , e) (d , nz , t) = d , nz ,
  through-cong {A = A} {V · (scalar d · K)} {scalar d · L}
    (≋-trans (≋-sym (·-assoc V (scalar d) K)) (≋-trans (·-cong {B = K} (≋-sym (scalar-central d V)) ≋-refl)
      (≋-trans (·-assoc (scalar d) V K) (·-cong {A = scalar d} ≋-refl e))))
    (through-left {A = A} {scalar d · K} V t)

-- If (row A + row K)/row A is torsion and row L is torsion modulo row A + row K, then row L is torsion modulo row A.
torsion-trans : {A : Matrix a n} {K : Matrix k n} {L : Matrix p n} →
  Torsion A K → Torsion (vcat A K) L → Torsion A L
torsion-trans {a = a} {A = A} {K} {L} (d , nz , t) (e , ne , u) = d * e , Algebra.UniformizerValuation.*-nz R U nz ne ,
  through-cong {A = A} {scalar d · (scalar e · L)} {scalar (d * e) · L} product
    (through-trans {A = A} {scalar d · vcat A K} {scalar d · (scalar e · L)} both moved)
  where
  product : scalar d · (scalar e · L) ≋ scalar (d * e) · L
  product i j = trans (scalar-· d (scalar e · L) i j) (trans (*-congˡ (scalar-· e L i j))
    (trans (sym (*-assoc d e _)) (sym (scalar-· (d * e) L i j))))
  both : Through A (scalar d · vcat A K)
  both = through-cong {A = A} {vcat (scalar d · A) (scalar d · K)} {scalar d · vcat A K}
    (λ i j → trans (vcat-cong {A = scalar d · A} {λ i j → d * A i j} {scalar d · K} {λ i j → d * K i j}
      (scalar-· d A) (scalar-· d K) i j) (trans (entry i j) (sym (scalar-· d (vcat A K) i j))))
    (through-vcat {A = A} {scalar d · A} {scalar d · K} (scalar d , ≋-refl) t)
    where
    entry : vcat (λ i j → d * A i j) (λ i j → d * K i j) ≋ (λ i j → d * vcat A K i j)
    entry i j with splitAt a i
    ... | inj₁ _ = refl
    ... | inj₂ _ = refl
  moved : Through (scalar d · vcat A K) (scalar d · (scalar e · L))
  moved = proj₁ u , ≋-trans (≋-sym (·-assoc (proj₁ u) (scalar d) (vcat A K)))
    (≋-trans (·-cong {B = vcat A K} (≋-sym (scalar-central d (proj₁ u))) ≋-refl)
      (≋-trans (·-assoc (scalar d) (proj₁ u) (vcat A K)) (·-cong {A = scalar d} ≋-refl (proj₂ u))))

split : (A : Matrix a n) (K : Matrix k n) → Torsion A K →
  length A P.≡ length (relations A K) ℕ.+ length (vcat A K)
split A K t = additive U {B = A} {K} {relations A K} (S.smith A) (S.smith (relations A K)) (S.smith (vcat A K))
  (torsion-rank {A = A} {K} t) (Relative.realize wk A K (relations A K) through-refl) (Relative.lift wk A K)

-- Two subquotients with the same relations have the same length.
relations-length : {A : Matrix a n} {K : Matrix k n} {B : Matrix b m} {L : Matrix k m} →
  (∀ {q} (V : Matrix q k) → Through A (V · K) → Through B (V · L)) →
  (∀ {q} (V : Matrix q k) → Through B (V · L) → Through A (V · K)) →
  length (relations A K) P.≡ length (relations B L)
relations-length {A = A} {K} {B} {L} f g = length-span
  (Relative.lift wk A K (relations B L) (g (relations B L) (Relative.realize wk B L (relations B L) through-refl)))
  (Relative.lift wk B L (relations A K) (f (relations A K) (Relative.realize wk A K (relations A K) through-refl)))

------------------------------------------------------------------------
-- Cokernels of length zero

private
  unit-valuation : ∀ {x y} (nx : ¬ (x ≈ 0#)) (ny : ¬ (y ≈ 0#)) → x * y ≈ 1# → valuation U x nx P.≡ 0
  unit-valuation {x} {y} nx ny e = NP.m+n≡0⇒m≡0 (valuation U x nx) (P.trans (P.sym (valuation-mul U x y nx ny))
    (P.trans (exponent-cong U (Algebra.UniformizerValuation.*-nz R U nx ny) (1≉0 U) e) one))
    where
    v₁ = valuation U 1# (1≉0 U)
    one : v₁ P.≡ 0
    one = NP.+-cancelˡ-≡ v₁ v₁ 0 (P.trans (P.sym (valuation-mul U 1# 1# (1≉0 U) (1≉0 U)))
      (P.trans (exponent-cong U (Algebra.UniformizerValuation.*-nz R U (1≉0 U) (1≉0 U)) (1≉0 U) (*-identityʳ 1#))
        (P.sym (NP.+-identityʳ v₁))))

-- If every V with V·G = 0 is in row A, and A·G = 0, then coker A is torsion-free.
saturated-length : (A : Matrix a m) (G : Matrix m n) → A · G ≋ O →
  (∀ {q} (V : Matrix q m) → V · G ≋ O → Through A V) → length A P.≡ 0
saturated-length A G zero-composite spans = P.trans (factored-length U (S.smith A) F)
  (unit-valuation nonzero W-nz (trans (*-comm _ _) (trans (sym (det-mul W Q)) (trans (det-cong WQ) (det-identity (rank (S.smith A)))))))
  where
  F = factorization U (S.smith A)
  open Factorization F
  QTG : Q · (T · G) ≋ O
  QTG = ≋-trans (≋-sym (·-assoc Q T G)) (≋-trans (·-cong {B = G} (≋-sym (proj₂ into)) ≋-refl)
    (≋-trans (·-assoc (proj₁ into) A G) (≋-trans (·-cong {A = proj₁ into} ≋-refl zero-composite) (·-zeroʳ (proj₁ into)))))
  -- det Q·(T·G) = 0, through adj applied on the left.
  TG : T · G ≋ O
  TG i j = Cancellation.cancel-scalar integral nonzero (trans (sym (scalar-· (det Q) (T · G) i j))
    (trans (·-cong {B = T · G} (≋-sym (proj₂ (adjugate-through Q))) ≋-refl i j)
      (trans (·-assoc (proj₁ (adjugate-through Q)) Q (T · G) i j)
        (trans (·-cong {A = proj₁ (adjugate-through Q)} ≋-refl QTG i j)
          (trans (·-zeroʳ (proj₁ (adjugate-through Q)) i j) (sym (zeroʳ _)))))))
  T-in : Through (Q · T) T
  T-in = through-trans {A = Q · T} {A} {T} onto (spans T TG)
  W = proj₁ T-in
  WQ : W · Q ≋ I
  WQ = ≋-trans (≋-sym (·-identityʳ (W · Q))) (≋-trans (·-cong {A = W · Q} ≋-refl (≋-sym split-T))
    (≋-trans (≋-sym (·-assoc (W · Q) T section)) (≋-trans (·-cong {B = section}
      (≋-trans (·-assoc W Q T) (proj₂ T-in)) ≋-refl) split-T)))
    where split-T = Factorization.split F
  W-nz : ¬ (det W ≈ 0#)
  W-nz z = 1≉0 U (trans (sym (det-identity (rank (S.smith A)))) (trans (sym (det-cong WQ)) (trans (det-mul W Q) (trans (*-congʳ z) (zeroˡ _)))))

-- Rows that span ker G.
kernel-span-length : (A : Matrix a m) (G : Matrix m n) → A · G ≋ O → Through A (kernel G) → length A P.≡ 0
kernel-span-length A G z t = saturated-length A G z
  (λ V e → through-trans {A = A} {kernel G} {V} t (ker-fact G V e))

trivial-length : (A : Matrix a n) → Through A I → length A P.≡ 0
trivial-length A t = saturated-length A (O {_} {0}) (λ _ ())
  (λ V _ → through-cong {A = A} {V · I} {V} (·-identityʳ V) (through-left {A = A} {I} V t))

------------------------------------------------------------------------
-- Homology of a composable pair D, G with D·G = 0

homology-length : (D : Matrix a m) (G : Matrix m n) → D · G ≋ O → Torsion D (kernel G) →
  length (relations D (kernel G)) P.≡ length D
homology-length D G z t = P.sym (P.trans (split D (kernel G) t)
  (P.trans (P.cong (length (relations D (kernel G)) ℕ.+_) (kernel-span-length (vcat D (kernel G)) G stacked
    (through-bottom {A = vcat D (kernel G)} {D} {kernel G} through-refl)))
    (NP.+-identityʳ _)))
  where
  stacked : vcat D (kernel G) · G ≋ O
  stacked = into-zero (through-vcat {A = kernel G} {D} {kernel G} (ker-fact G D z) through-refl)
    where
    into-zero : ∀ {q} {V : Matrix q _} → Through (kernel G) V → V · G ≋ O
    into-zero (L , e) = ≋-trans (·-cong {B = G} (≋-sym e) ≋-refl)
      (≋-trans (·-assoc L (kernel G) G) (≋-trans (·-cong {A = L} ≋-refl (ker-zero G)) (·-zeroʳ L)))

------------------------------------------------------------------------
-- Change of basis

-- If row A = row (B·Y) and Y has a right inverse Y′, then coker A is coker B plus a free module.
base-change : {A : Matrix a n} {B : Matrix b m} (Y : Matrix m n) (Y′ : Matrix n m) →
  Y · Y′ ≋ I → Through (B · Y) A → Through A (B · Y) → length A P.≡ length B
base-change {A = A} {B} Y Y′ YY′ f g = P.trans (length-span g f)
  (P.trans (factored-length U (S.smith (B · Y)) G) (P.sym (factored-length U (S.smith B) F)))
  where
  F = factorization U (S.smith B)
  open Factorization F
  G : Factorization U (B · Y) _
  G = record { Q = Q ; T = T · Y ; section = Y′ · section ; nonzero = nonzero
    ; split = ≋-trans (·-assoc T Y (Y′ · section)) (≋-trans (·-cong {A = T} ≋-refl
        (≋-trans (≋-sym (·-assoc Y Y′ section)) (≋-trans (·-cong {B = section} YY′ ≋-refl) (·-identityˡ section))))
        (Factorization.split F))
    ; into = through-cong {A = B · Y} {(Q · T) · Y} {Q · (T · Y)} (·-assoc Q T Y) (through-right {A = B} {Q · T} Y into)
    ; onto = through-trans {A = Q · (T · Y)} {(Q · T) · Y} {B · Y}
        (through-equal (Q · (T · Y)) ((Q · T) · Y) (≋-sym (·-assoc Q T Y))) (through-right {A = Q · T} {B} Y onto) }
