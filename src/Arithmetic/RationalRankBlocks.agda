{-# OPTIONS --safe --without-K #-}

-- Each row of B belongs to one of b blocks. Within a block we may
-- reindex rows and columns of A independently. A factorization of A
-- through r coordinates gives one of B through b copies of those
-- coordinates. This is block rank monotonicity followed by subadditivity.
module Arithmetic.RationalRankBlocks where

open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankBound using (rank-bound)
open import Arithmetic.RationalRankFactor using (factor)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Nat.Base as N using (ℕ; _≤_)
open import Data.Product.Base using (_×_; ∃; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; _ᵀ; I; sum; sum-cong-≋; *-distribˡ-sum; delta-left)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing)
  using (sum-combine)
open import Matrix.VecSystem (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing)
  using (·-transpose)

private
  variable m n p q b r s : ℕ

  Via : ∀ {m n} → ℕ → Matrix m n → Set
  Via {m} {n} r A = ∃ λ (L : Matrix m r) → ∃ λ (R : Matrix r n) → L · R ≋ A

  flip : ∀ {A : Matrix m n} → Via r A → Via r (A ᵀ)
  flip (L , R , eq) = R ᵀ , L ᵀ , λ i j → trans (sym (·-transpose L R i j)) (eq j i)

  bound : ∀ {A : Matrix m n} → Rank A s → Via r A → s ≤ r
  bound cert (L , R , eq) = rank-bound cert L R eq

  -- A Kronecker delta selects one of the b sums of length r.
  select-sum : ∀ b r (t : Fin b) (u : Fin r → ℚ) (v : Fin b → Fin r → ℚ) →
    sum {b N.* r} (λ k → (I t (proj₁ (remQuot {b} r k)) * u (proj₂ (remQuot {b} r k))) *
      v (proj₁ (remQuot {b} r k)) (proj₂ (remQuot {b} r k))) ≡ sum {r} (λ l → u l * v t l)
  select-sum b r t u v = trans (sum-combine b {r} (λ k → term (remQuot {b} r k)))
    (trans (sum-cong-≋ {b} block) (delta-left t inner))
    where
    term : Fin b × Fin r → ℚ
    term (s , l) = (I t s * u l) * v s l
    inner : Fin b → ℚ
    inner s = sum {r} (λ l → u l * v s l)
    block : ∀ s → sum {r} (λ l → term (remQuot {b} r (Data.Fin.Base.combine {b} {r} s l))) ≡ I t s * inner s
    block s = trans (sum-cong-≋ {r} (λ l → trans (cong term (remQuot-combine {b} {r} s l))
      (Q.*-assoc (I t s) (u l) (v s l)))) (sym (*-distribˡ-sum {r} (I t s) (λ l → u l * v s l)))

  -- The left factor selects the matching block with a Kronecker delta.
  rows : ∀ {A : Matrix m n} {B : Matrix p q} → Via r A →
    (tag : Fin p → Fin b) (f : Fin p → Fin m) (g : Fin b → Fin q → Fin n) →
    (∀ i j → B i j ≡ A (f i) (g (tag i) j)) → Via (b N.* r) B
  rows {p = p} {q} {r = r} {b} {B = B} (L , R , eq) tag f g entry = left , right , law
    where
    left : Matrix p (b N.* r)
    left i k = I (tag i) (proj₁ u) * L (f i) (proj₂ u)
      where u = remQuot {b} r k

    right : Matrix (b N.* r) q
    right k j = R (proj₂ u) (g (proj₁ u) j)
      where u = remQuot {b} r k

    law : ∀ i j → (left · right) i j ≡ B i j
    law i j = trans (select-sum b r (tag i) (L (f i)) (λ t l → R l (g t j)))
      (trans (eq (f i) (g (tag i) j)) (sym (entry i j)))

rank-row-blocks : ∀ {A : Matrix m n} {B : Matrix p q} → Rank A r → Rank B s →
  (tag : Fin p → Fin b) (f : Fin p → Fin m) (g : Fin b → Fin q → Fin n) →
  (∀ i j → B i j ≡ A (f i) (g (tag i) j)) → s ≤ b N.* r
rank-row-blocks {A = A} {B} ra rb tag f g entry =
  bound rb (rows {A = A} {B} (factor ra) tag f g entry)

rank-col-blocks : ∀ {A : Matrix m n} {B : Matrix p q} → Rank A r → Rank B s →
  (tag : Fin q → Fin b) (f : Fin b → Fin p → Fin m) (g : Fin q → Fin n) →
  (∀ i j → B i j ≡ A (f (tag j) i) (g j)) → s ≤ b N.* r
rank-col-blocks {A = A} {B} ra rb tag f g entry =
  bound rb (flip {A = B ᵀ} (rows {A = A ᵀ} {B ᵀ} (flip {A = A} (factor ra)) tag g f (λ j i → entry i j)))
