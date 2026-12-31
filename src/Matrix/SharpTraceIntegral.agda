{-# OPTIONS --safe --without-K #-}
-- The sharp trace bound for integral data: c₁² ≤ n²q.
--
-- Let P(T) = 1 + c₁T + … + cₙTⁿ with c₁ the image of an integer, q and C natural numbers ≥ 1, and
-- |powerSum P (2j)| ≤ C·qʲ for j ≥ 1. Over an archimedean discrete ordered field,
--   `sharp-trace-integral`: c₁² ≤ n²q.
-- Proof. `sharp-trace-bound` with ε = δ = 1/(4n²) and T = 4n²·qC gives c₁² ≤ n²q + 1/2. Both c₁² and n²q are
-- images of integers (`Arithmetic.IntegerTransport`), and an integer at most 1/2 above another is at most it.
-- With n = 2g this is the bound |a| ≤ 2g√q for the trace of Frobenius, once the zeta function of the curve is known
-- to be rational with numerator of degree 2g; that rationality is not proved here.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Matrix.SharpTraceIntegral (K : DiscreteOrderedField) where

open import Data.Integer.Base as ℤ using (ℤ; -[1+_]) renaming (+_ to ℤ+)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing) using (sum)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid commutativeRing) using (_×_)
open import Arithmetic.IntegerTransport commutativeRing using (fromℕ; fromℤ; fromℕ-*; fromℤ-+; fromℤ-*; fromℤ-neg)
open import Polynomial.PowerSumRecursion commutativeRing using (powerSum)
open import Algebra.GraeffeGrowthBound K using (∣_∣)
open import Matrix.TraceSquareBound K using (_^_)
open import Matrix.SharpTraceBound K using (sharp-trace-bound)

private
  fromℕ-nonneg : ∀ n → 0# ≤ fromℕ n
  fromℕ-nonneg zero = ≤-refl
  fromℕ-nonneg (suc n) = subst (_≤ 1# + fromℕ n) (+-identityˡ 0#) (+-mono 0≤1 (fromℕ-nonneg n))

  fromℕ-ge1 : ∀ n → 1# ≤ fromℕ (suc n)
  fromℕ-ge1 n = subst (_≤ 1# + fromℕ n) (+-identityʳ 1#) (+-monoʳ-≤ 1# (fromℕ-nonneg n))

  ×-fromℕ : ∀ n → n × 1# ≡ fromℕ n
  ×-fromℕ zero = refl
  ×-fromℕ (suc n) = cong (1# +_) (×-fromℕ n)

  sum-one : ∀ n → sum {n} (λ _ → 1#) ≡ fromℕ n
  sum-one zero = refl
  sum-one (suc n) = cong (1# +_) (sum-one n)

-- An integer at most r < 1 above a natural number is at most that number.
round : ∀ (z : ℤ) N r → r < 1# → fromℤ z ≤ fromℕ N + r → fromℤ z ≤ fromℕ N
round z N r r<1 le = go (ℤ+ N ℤ.- z) (trans (fromℤ-+ (ℤ+ N) (ℤ.- z)) (cong (fromℕ N +_) (fromℤ-neg z)))
  where
  go : ∀ d → fromℤ d ≡ fromℕ N - fromℤ z → fromℤ z ≤ fromℕ N
  go (ℤ+ k) e = diff-nonneg⇒≤ (subst (0# ≤_) e (fromℕ-nonneg k))
  go -[1+ k ] e = ⊥-elim (r<1 (subst₂ _≤_ (solve 1 (λ x → x :+ con (ℤ.+ 1) :+ :- x := con (ℤ.+ 1)) refl (fromℕ N))
      (solve 2 (λ x r → x :+ r :+ :- x := r) refl (fromℕ N) r) (+-monoˡ-≤ (- fromℕ N) (≤-trans above le))))
    where
    zeq : fromℤ z ≡ fromℕ N + (1# + fromℕ k)
    zeq = trans (solve 2 (λ x z → z := x :- (x :- z)) refl (fromℕ N) (fromℤ z))
      (trans (cong (λ t → fromℕ N - t) (sym e)) (cong (fromℕ N +_) (neg-neg _)))
    above : fromℕ N + 1# ≤ fromℤ z
    above = subst (fromℕ N + 1# ≤_) (sym zeq)
      (+-monoʳ-≤ (fromℕ N) (subst (_≤ 1# + fromℕ k) (+-identityʳ 1#) (+-monoʳ-≤ 1# (fromℕ-nonneg k))))

module _ (m : ℕ) (c : ℕ → Carrier) (c0 : c 0 ≡ 1#) where

  open import Matrix.SharpTraceEven K m c c0 using (P)

  sharp-trace-integral : (z : ℤ) → c 1 ≡ fromℤ z → (Q Cn : ℕ) →
    (∀ j → ∣ powerSum P (2 ℕ.* suc j) ∣ ≤ fromℕ (suc Cn) * fromℕ (suc Q) ^ suc j) →
    (∀ x → Σ ℕ (λ k → x ≤ k × 1#)) →
    c 1 * c 1 ≤ fromℕ (suc m ℕ.* suc m ℕ.* suc Q)
  sharp-trace-integral z c1 Q Cn hyp arch =
    subst (_≤ fromℕ (n ℕ.* n ℕ.* suc Q)) (trans (fromℤ-* z z) (cong₂ _*_ (sym c1) (sym c1)))
      (round (z ℤ.* z) (n ℕ.* n ℕ.* suc Q) r r<1
        (subst₂ _≤_ (trans (cong₂ _*_ c1 c1) (sym (fromℤ-* z z))) split bound))
    where
    n = suc m
    nF = fromℕ n
    q = fromℕ (suc Q)
    Cb = fromℕ (suc Cn)
    N4 = fromℕ (4 ℕ.* (n ℕ.* n))
    N4>0 : 0# < N4
    N4>0 = <-≤-trans 0<1 (fromℕ-ge1 (ℕ.pred (4 ℕ.* (n ℕ.* n))))
    e = proj₁ (inverse N4 (pos⇒≢0 N4>0))
    N4e : N4 * e ≡ 1#
    N4e = proj₂ (inverse N4 (pos⇒≢0 N4>0))
    e>0 : 0# < e
    e>0 le = 0<1 (subst (_≤ 0#) N4e (subst (N4 * e ≤_) (zeroʳ N4) (*-mono-nonneg (<⇒≤ N4>0) le)))
    T = (suc Cn ℕ.* suc Q) ℕ.* (4 ℕ.* (n ℕ.* n))
    CT : Cb * q ≤ (T × 1#) * e
    CT = ≤-reflexive (sym (trans (cong (_* e) (trans (×-fromℕ T) (trans (fromℕ-* (suc Cn ℕ.* suc Q) (4 ℕ.* (n ℕ.* n)))
      (cong (_* N4) (fromℕ-* (suc Cn) (suc Q))))))
      (trans (*-assoc (Cb * q) N4 e) (trans (cong (Cb * q *_) N4e) (*-identityʳ _)))))
    bound : c 1 * c 1 ≤ sum {n} (λ _ → 1#) * (sum {n} (λ _ → 1#) * (q + e + e))
    bound = sharp-trace-bound m c c0 q Cb (fromℕ-ge1 Q) (<-≤-trans 0<1 (fromℕ-ge1 Cn)) hyp e e>0 T CT e e>0 arch
    r = nF * nF * (e + e)
    nnq : fromℕ (n ℕ.* n ℕ.* suc Q) ≡ nF * nF * q
    nnq = trans (fromℕ-* (n ℕ.* n) (suc Q)) (cong (_* q) (fromℕ-* n n))
    split : sum {n} (λ _ → 1#) * (sum {n} (λ _ → 1#) * (q + e + e)) ≡ fromℕ (n ℕ.* n ℕ.* suc Q) + r
    split = trans (cong₂ (λ a b → a * (b * (q + e + e))) (sum-one n) (sum-one n))
      (trans (solve 3 (λ F q e → F :* (F :* (q :+ e :+ e)) := F :* F :* q :+ F :* F :* (e :+ e)) refl nF q e)
        (cong (_+ r) (sym nnq)))
    r+r : r + r ≡ 1#
    r+r = trans (solve 2 (λ F e → F :* F :* (e :+ e) :+ F :* F :* (e :+ e)
                   := (con (ℤ.+ 1) :+ (con (ℤ.+ 1) :+ (con (ℤ.+ 1) :+ (con (ℤ.+ 1) :+ con (ℤ.+ 0))))) :* (F :* F) :* e) refl nF e)
      (trans (cong (_* e) (sym (fromℕ-* 4 (n ℕ.* n) |> λ p → trans p (cong (fromℕ 4 *_) (fromℕ-* n n))))) N4e)
      where
      _|>_ : ∀ {A B : Set} → A → (A → B) → B
      x |> f = f x
    r<1 : r < 1#
    r<1 le = 0<1 (subst (1# + 1# ≤_) r+r (+-mono le le) |> λ h → subst (_≤ 0#) (solve 0 (con (ℤ.+ 1) :+ con (ℤ.+ 1) :- con (ℤ.+ 1) := con (ℤ.+ 1)) refl)
                 (subst (1# + 1# - 1# ≤_) (-‿inverseʳ 1#) (+-monoˡ-≤ (- 1#) h)))
      where
      _|>_ : ∀ {A B : Set} → A → (A → B) → B
      x |> f = f x
