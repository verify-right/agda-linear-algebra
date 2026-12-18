{-# OPTIONS --safe --without-K #-}
-- Determinantal divisors of a Smith normal form, over any commutative ring.
--
-- Let D be in Smith form with pivots d₀ ∥ d₁ ∥ … (`Algebra.EuclideanSmith`).
-- Write prefix k = d₀·d₁·…·d_{k−1}, the product of the first k pivots, taken
-- to be 0 beyond the rank. Then for every k:
--
--   * prefix k divides every k × k minor of any matrix equivalent to D
--     (`Divisors.divides`), and
--   * prefix k is divisible by every common divisor of those minors
--     (`Divisors.greatest`).
--
-- So prefix k is a greatest common divisor of the k × k minors, which depends
-- only on the matrix, not on the Smith form chosen. The invariant factors are
-- therefore determined up to units: `associate`.
--
-- The proof is the classical one. A k-row by k-column compression L·A·R
-- expands by the Cauchy–Binet formula into a sum of terms, each a product of
-- k entries drawn from distinct rows of A; the i-th of these is divisible by
-- the i-th pivot (`row`), so each term is divisible by prefix k (`terms`).
-- Conversely the leading k × k minor of a Smith form is exactly prefix k
-- (`leading`), so any common divisor of the minors divides it.
--
-- This is the generic counterpart of `Integer.SmithDivisors`, which proves the
-- same statements for ℤ with the standard-library signed divisibility.
-- References: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chapter VI,
--   §3 (determinantal divisors D_k and invariant factors); S. Lang, Algebra,
--   rev. 3rd ed., Ch. XIII, Theorem 4.2.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.SmithDivisors {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; suc; zero; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; inject≤; toℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂; Σ; _×_)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘; tabulate∘lookup)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Matrix.Base semiring using (Matrix; _·_; sum-cong-≋; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Matrix.Determinant R using (det; term; D; box; box-cong; box-const-zero; det-cong; Row)
open import Matrix.Determinant.Sign R using (ε; Increasing; increasing?)
open import Matrix.Determinant.Block R using (det-block)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.CauchyBinet R using (cauchy-binet; restrict; increasing-weight; rows-times)
open import Matrix.Equivalence R using (certificate; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible)
import Algebra.EuclideanSmith R E M as S
open S using (_∥_; Smith; Result)

private
  variable m n k r : ℕ

------------------------------------------------------------------------
-- Divisibility of products

private
  -- Rearranging a product of two products.
  shuffle : ∀ a b x y → (a * b) * (x * y) ≈ (a * x) * (b * y)
  shuffle a b x y = begin
    (a * b) * (x * y)  ≈⟨ *-assoc a b (x * y) ⟩
    a * (b * (x * y))  ≈⟨ *-congˡ (sym (*-assoc b x y)) ⟩
    a * ((b * x) * y)  ≈⟨ *-congˡ (*-congʳ (*-comm b x)) ⟩
    a * ((x * b) * y)  ≈⟨ *-congˡ (*-assoc x b y) ⟩
    a * (x * (b * y))  ≈⟨ sym (*-assoc a x (b * y)) ⟩
    (a * x) * (b * y)  ∎

  -- Divisibility respects equality of the divisor.
  ∥-left : ∀ {a a′ x} → a ≈ a′ → a ∥ x → a′ ∥ x
  ∥-left e (p , f) = p , trans f (*-congʳ e)

  -- A product of divisors divides the product.
  ∥-mul : ∀ {a b x y} → a ∥ x → b ∥ y → (a * b) ∥ (x * y)
  ∥-mul {a} {b} {x} {y} (p , e) (q , f) = p * q , (begin
    x * y              ≈⟨ *-cong e f ⟩
    (a * p) * (b * q)  ≈⟨ shuffle a p b q ⟩
    (a * b) * (p * q)  ∎)

  -- The k-fold products telescope: prefix (suc k) = d₀ · prefix′ k.
  product : (ℕ → Carrier) → ℕ → Carrier
  product g zero = 1#
  product g (suc k) = g 0 * product (λ i → g (suc i)) k

------------------------------------------------------------------------
-- The pivots and their prefix products

-- The i-th pivot; 0# once the pivots run out.
factor : {A : Matrix m n} → Smith A → ℕ → Carrier
factor (S.pivot d B nz e dv s) zero = d
factor (S.pivot d B nz e dv s) (suc i) = factor s i
factor _ _ = 0#

-- The product of the first k pivots.
prefix : {A : Matrix m n} → Smith A → ℕ → Carrier
prefix s = product (factor s)

-- d divides every k × k minor of A.
Divides : Matrix m n → ℕ → Carrier → Set _
Divides A k d = ∀ (i : Fin k → Fin _) (j : Fin k → Fin _) → d ∥ det (λ u v → A (i u) (j v))

------------------------------------------------------------------------
-- Every compression is divisible by the prefix product

private
  -- From row u on, every entry of row u is divisible by the i-th pivot.
  row : {A : Matrix m n} (s : Smith A) (i : ℕ) (u : Fin m) → i ≤ toℕ u →
    ∀ j → factor s i ∥ A u j
  row (S.no-rows _) i ()
  row (S.no-cols _) i u h ()
  row (S.zeros A e) i u h j = S.∥-cong (sym (e u j)) S.∥-zero
  row (S.pivot d B nz e dv s) zero Fin.zero h Fin.zero =
    S.∥-cong (sym (e Fin.zero Fin.zero)) S.∥-refl
  row (S.pivot d B nz e dv s) zero Fin.zero h (Fin.suc j) =
    S.∥-cong (sym (e Fin.zero (Fin.suc j))) S.∥-zero
  row (S.pivot d B nz e dv s) i (Fin.suc u) h Fin.zero =
    S.∥-cong (sym (e (Fin.suc u) Fin.zero)) S.∥-zero
  row (S.pivot d B nz e dv s) zero (Fin.suc u) h (Fin.suc j) =
    S.∥-cong (sym (e (Fin.suc u) (Fin.suc j))) (dv u j)
  row (S.pivot d B nz e dv s) (suc i) (Fin.suc u) (s≤s h) (Fin.suc j) =
    S.∥-cong (sym (e (Fin.suc u) (Fin.suc j))) (row s i u h j)

  weaken : ∀ {i j} (v : Vec (Fin m) r) → i ≤ j → Increasing j v → Increasing i v
  weaken [] h e = e
  weaken (u ∷ v) h (p , q) = NP.≤-trans h p , q

  -- Each term of the expansion is divisible by the product of the pivots
  -- from index i on: the a-th factor comes from a row of index ≥ i + a.
  terms : {A : Matrix m n} (s : Smith A) (Rm : Matrix n k) (i : ℕ)
    (g : ℕ → Carrier) → (∀ l → g l ≈ factor s (l ℕ.+ i)) →
    (v : Vec (Fin m) r) → Increasing i v → (w : Vec (Fin k) r) →
    product g r ∥ term (map (A · Rm) v) w
  terms s Rm i g h [] inc [] = S.∥-refl
  terms {A = A} s Rm i g h (u ∷ v) (p , q) (j ∷ w) =
    ∥-mul entry (terms s Rm (suc i) (λ l → g (suc l))
      (λ l → trans (h (suc l)) (reflexive (P.cong (factor s) (P.sym (NP.+-suc l i))))) v
      (weaken v (s≤s p) q) w)
    where
    entry : g 0 ∥ (A · Rm) u j
    entry = ∥-left (sym (h 0)) (S.∥-sum _ _ λ l → S.∥-mulʳ (Rm l j) (row s i u p l))

  box-div : ∀ {m n} h (f : Vec (Fin m) n → Carrier) → (∀ v → h ∥ f v) → h ∥ box f
  box-div {n = zero} h f e = e []
  box-div {n = suc n} h f e = S.∥-sum h _ λ i → box-div h (λ v → f (i ∷ v)) (λ v → e (i ∷ v))

-- Every k-row by k-column compression of a Smith form is divisible by the
-- product of the first k pivots.
compression : {A : Matrix m n} (s : Smith A) (L : Matrix k m) (Rm : Matrix n k) →
  prefix s k ∥ det (L · (A · Rm))
compression {m} {n} {k} {A} s L Rm = S.∥-cong (sym expansion) (box-div _ f each)
  where
  B = A · Rm
  f : Vec (Fin m) k → Carrier
  f v = increasing-weight v * (D (map B v) * D (map (restrict v) (tabulate L)))
  expansion : det (L · B) ≈ box f
  expansion = trans (reflexive (P.cong D (tabulate-∘ (λ rw j → sum (λ l → rw l * B l j)) L)))
    (cauchy-binet (tabulate L) B)
  each : ∀ v → prefix s k ∥ f v
  each v with increasing? 0 v
  ... | no _ = S.∥-cong (sym (zeroˡ _)) S.∥-zero
  ... | yes inc = S.∥-cong (sym (*-identityˡ (D (map B v) * D (map (restrict v) (tabulate L)))))
        (S.∥-mulʳ (D (map (restrict v) (tabulate L)))
        (box-div (prefix s k) (λ w → ε w * term (map B v) w)
          (λ w → S.∥-mulˡ (ε w) (terms s Rm 0 (factor s)
            (λ l → reflexive (P.cong (factor s) (P.sym (NP.+-identityʳ l)))) v inc w))))

------------------------------------------------------------------------
-- The leading minor is exactly the prefix product

private
  first : k ≤ m → Fin k → Fin m
  first p i = inject≤ i p

  leading : {A : Matrix m n} (s : Smith A) (p : k ≤ m) (q : k ≤ n) →
    det (λ u v → A (first p u) (first q v)) ≈ prefix s k
  leading {k = zero} s p q = *-identityˡ 1#
  leading {k = suc k} {A = A} (S.zeros A′ e) (s≤s p) (s≤s q) =
    trans (trans (det-block (λ u v → A (first (s≤s p) u) (first (s≤s q) v)) (λ i → e _ _))
      (trans (*-congʳ (e Fin.zero Fin.zero)) (zeroˡ _)))
      (sym (zeroˡ (product (λ i → factor (S.zeros A′ e) (suc i)) k)))
  leading {k = suc k} {A = A} (S.pivot d B nz e dv s) (s≤s p) (s≤s q) =
    trans (det-block (λ u v → A (first (s≤s p) u) (first (s≤s q) v)) (λ i → e _ _))
      (*-cong (e Fin.zero Fin.zero)
        (trans (det-cong (λ u v → e (Fin.suc (first p u)) (Fin.suc (first q v))))
          (leading s p q)))

private
  -- Row multilinearity: if a divisor divides every k-row selection of B,
  -- it divides det (L · B).
  rows : ∀ {m k} e (L′ : Matrix k m) (B : Matrix m k) →
    (∀ (i : Fin k → Fin m) → e ∥ det (λ a b → B (i a) b)) → e ∥ det (L′ · B)
  rows {m} {k} e L′ B hh = S.∥-cong (sym expansion) (box-div e f each)
    where
    f : Vec (Fin m) k → Carrier
    f v = increasing-weight v * (D (map B v) * D (map (restrict v) (tabulate L′)))
    expansion : det (L′ · B) ≈ box f
    expansion = trans (reflexive (P.cong D (tabulate-∘ (λ rw j → sum (λ l → rw l * B l j)) L′)))
      (cauchy-binet (tabulate L′) B)
    each : ∀ (v : Vec (Fin m) k) → e ∥ f v
    each v with increasing? 0 v
    ... | no _ = S.∥-cong (sym (zeroˡ _)) S.∥-zero
    ... | yes inc = S.∥-cong (sym (*-identityˡ (D (map B v) * D (map (restrict v) (tabulate L′)))))
          (S.∥-mulʳ (D (map (restrict v) (tabulate L′)))
            (S.∥-cong (reflexive (P.cong D (P.trans (tabulate-∘ B (lookup v))
              (P.cong (map B) (tabulate∘lookup v))))) (hh (lookup v))))

  columns : ∀ {n k} e (B : Matrix k n) (R′ : Matrix n k) →
    (∀ (j : Fin k → Fin n) → e ∥ det (λ a b → B a (j b))) → e ∥ det (B · R′)
  columns {n} {k} e B R′ hh = S.∥-cong
    (trans (det-cong (λ i j → sum-cong-≋ (λ l → *-comm (R′ l i) (B j l))))
      (det-transpose (B · R′)))
    (rows e (λ i j → R′ j i) (λ i j → B j i)
      λ j → S.∥-cong (sym (det-transpose (λ a b → B a (j b)))) (hh j))

-- Divisibility of all k × k minors transports along compressions.
transport : {A : Matrix m n} {d : Carrier} → Divides A k d →
  (L : Matrix k m) (Rm : Matrix n k) → d ∥ det (L · (A · Rm))
transport {A = A} {d} h L Rm = rows d L (A · Rm) λ i → columns d (λ u → A (i u)) Rm (h i)

------------------------------------------------------------------------
-- The prefix products are the determinantal divisors

module Divisors {m n} {A : Matrix m n} (r : Result A) where
  private
    nrm = S.Result.normal r
    eqv = S.Result.equivalent r
    Dm = S.Result.D r
    U = left-factor eqv
    V = right-factor eqv
    X = inverse (left-invertible eqv)
    Y = inverse (right-invertible eqv)

    back : X · (Dm · Y) ≋ A
    back = ≋-trans (·-cong {A = X} ≋-refl (≋-trans (·-cong {B = Y} (≋-sym (certificate eqv)) ≋-refl)
      (≋-trans (·-assoc (U · A) V Y) (≋-trans (·-cong {A = U · A} ≋-refl (right (right-invertible eqv)))
        (·-identityʳ (U · A))))))
      (≋-trans (≋-sym (·-assoc X U A)) (≋-trans (·-cong {B = A} (left (left-invertible eqv)) ≋-refl)
        (·-identityˡ A)))

  -- The product of the first k pivots divides every k × k minor of A.
  divides : ∀ k → Divides A k (prefix nrm k)
  divides k i j = S.∥-cong (det-cong (λ u v → back (i u) (j v)))
    (compression nrm (λ u → X (i u)) (λ a v → Y a (j v)))

  -- and is divisible by every common divisor of them.
  greatest : k ≤ m → k ≤ n → ∀ d → Divides A k d → d ∥ prefix nrm k
  greatest p q d h = S.∥-cong
    (trans (det-cong (λ i j →
      trans (sym (·-assoc U A V (first p i) (first q j))) (certificate eqv (first p i) (first q j))))
      (leading nrm p q))
    (transport {A = A} h (λ i → U (first p i)) (λ a j → V a (first q j)))

-- Any two Smith forms of the same matrix have associate prefix products:
-- each divides the other, so the invariant factors are determined up to
-- units. This is the uniqueness half of the Smith normal form.
associate : ∀ {m n} {A : Matrix m n} (r r′ : Result A) (k : ℕ) → k ≤ m → k ≤ n →
  (prefix (S.Result.normal r) k ∥ prefix (S.Result.normal r′) k)
  × (prefix (S.Result.normal r′) k ∥ prefix (S.Result.normal r) k)
associate r r′ k p q =
  Divisors.greatest r′ p q (prefix (S.Result.normal r) k) (Divisors.divides r k) ,
  Divisors.greatest r p q (prefix (S.Result.normal r′) k) (Divisors.divides r′ k)
