{-# OPTIONS --safe --without-K #-}
-- Coordinates modulo a monic polynomial in the companion matrix.
--
-- Let f be monic of degree n = m + 1 and C its companion matrix, as in
-- `Matrix.Resultant`. The column 0 of p(C) (`coord p`) holds the
-- coefficients of p mod f:
--   * `coord-short`, `coord-below`: coord r is the coefficient vector of r
--     if deg r < n;
--   * `column`: the column j of p(C) is coord (p·X^j);
--   * `reduction`: p = r + f·w with deg r < n;
--   * `coord-zero`: coord p = 0 gives f ∣ p.
-- So 1, X, …, X^m is a basis of R[X]/(f) over any commutative ring.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter V, §1, Proposition 1.4.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
module Matrix.ResultantBridge {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m : ℕ) (g : ℕ → R)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_; _++_; length; take)
open import Data.Vec.Base using (Vec; []; _∷_; toList)
open import Data.List.Properties using (length-take)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂; subst)
open import Matrix.Resultant isRing m g
open import Matrix.Companion Ring m g using (C; n)
open import Matrix.Evaluation isRing C
open import Matrix.Determinant Ring using (det-cong)
open import Matrix.Base (CommutativeRing.semiring Ring) using (sum; sum-cong-≋; sum-zero; delta-left; delta-right)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (∑-distrib-+)
import Polynomial.Monogenic as Monogenic
import Matrix.Companion as Companion
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribˡ-sum)
private module K = CommutativeRing Ring
private module Q = CommutativeRing polyRing

res-cong : ∀ {p q} → p ≈ₚ q → res p ≡ res q
res-cong e = det-cong (ev-cong e)

------------------------------------------------------------------------
-- Coefficients of f.

coeff-tail-below : ∀ k j i → i < k → coeff (tail-poly k j) i ≡ g (j ℕ.+ i)
coeff-tail-below (suc k) j zero _ = cong g (sym (ℕP.+-identityʳ j))
  where import Data.Nat.Properties as ℕP
coeff-tail-below (suc k) j (suc i) (s≤s lt) =
  trans (coeff-tail-below k (suc j) i lt) (cong g (sym (ℕP.+-suc j i)))
  where import Data.Nat.Properties as ℕP

coeff-tail-top : ∀ k j → coeff (tail-poly k j) k ≡ 1#
coeff-tail-top zero j = refl
coeff-tail-top (suc k) j = coeff-tail-top k (suc j)

coeff-tail-above : ∀ k j i → k < i → coeff (tail-poly k j) i ≡ 0#
coeff-tail-above zero j (suc i) _ = refl
coeff-tail-above (suc k) j (suc i) (s≤s lt) = coeff-tail-above k (suc j) i lt

------------------------------------------------------------------------
-- The monomials and short polynomials.

Xpow : ℕ → Poly
Xpow zero = const 1#
Xpow (suc j) = 0# ∷ Xpow j

coord : Poly → Fin n → R
coord p i = ev p i F.zero

coord-cong : ∀ {p q} → p ≈ₚ q → ∀ i → coord p i ≡ coord q i
coord-cong e i = ev-cong e i F.zero

coord-+ : ∀ p q i → coord (p +ₚ q) i ≡ coord p i + coord q i
coord-+ p q i = ev-+ p q i F.zero

coord-* : ∀ p q i → coord (p *ₚ q) i ≡ sum {n} (λ l → ev p i l * coord q l)
coord-* p q i = ev-* p q i F.zero

private
  shifted : (Fin n → R) → Fin n → R
  shifted v F.zero = 0#
  shifted v (F.suc i) = v (F.inject₁ i)

  -- C·v for a column v whose last entry is 0 is the shift of v.
  shift-column : ∀ (v : Fin n → R) → v (F.fromℕ m) ≡ 0# → ∀ i →
    sum {n} (λ l → C i l * v l) ≡ shifted v i
  shift-column v z i = trans (sum-cong-≋ {n} (λ l → K.distribʳ (v l) (Companion.sh Ring m g I i l) (- g (toℕ i) * I (F.fromℕ m) l)))
    (trans (∑-distrib-+ {n} (λ l → Companion.sh Ring m g I i l * v l) (λ l → (- g (toℕ i) * I (F.fromℕ m) l) * v l)) (trans (cong₂ _+_ (first i)
      (trans (sum-cong-≋ {n} (λ l → K.*-assoc (- g (toℕ i)) (I (F.fromℕ m) l) (v l)))
      (trans (sym (*-distribˡ-sum {n} (- g (toℕ i)) (λ l → I (F.fromℕ m) l * v l)))
      (trans (cong (- g (toℕ i) *_) (trans (delta-left (F.fromℕ m) v) z)) (K.zeroʳ _)))))
      (K.+-identityʳ _)))
    where
    first : ∀ i → sum {n} (λ l → Companion.sh Ring m g I i l * v l) ≡ shifted v i
    first F.zero = trans (sum-cong-≋ {n} (λ l → K.zeroˡ (v l))) (sum-zero n)
    first (F.suc i) = delta-left (F.inject₁ i) v

coord-short : ∀ r → length r ≤ n → ∀ i → coord r i ≡ coeff r (toℕ i)
coord-short [] _ i = refl
coord-short (c ∷ r) (s≤s le) i =
  trans (cong (c * I i F.zero +_) (shift-column (coord r) top i)) (entry i)
  where
  import Data.Nat.Properties as ℕP
  import Data.Fin.Properties as FP
  IH : ∀ i → coord r i ≡ coeff r (toℕ i)
  IH = coord-short r (ℕP.m≤n⇒m≤1+n le)
  beyond : ∀ (r : Poly) d → length r ≤ d → coeff r d ≡ 0#
  beyond [] d _ = refl
  beyond (a ∷ r) (suc d) (s≤s le) = beyond r d le
  top : coord r (F.fromℕ m) ≡ 0#
  top = trans (IH (F.fromℕ m)) (trans (cong (coeff r) (FP.toℕ-fromℕ m)) (beyond r m le))
  entry : ∀ i → c * I i F.zero + shifted (coord r) i ≡ coeff (c ∷ r) (toℕ i)
  entry F.zero = trans (cong₂ _+_ (K.*-identityʳ c) refl) (K.+-identityʳ c)
  entry (F.suc i) = trans (cong₂ _+_ (K.zeroʳ c) (trans (IH (F.inject₁ i)) (cong (coeff r) (FP.toℕ-inject₁ i))))
    (K.+-identityˡ _)

-- coord r is the coefficient vector of any r of degree below n.
coord-below : ∀ r → (∀ d → n ≤ d → coeff r d ≡ 0#) → ∀ i → coord r i ≡ coeff r (toℕ i)
coord-below r z i = trans (coord-cong {r} {take n r} (≈-sym (truncate n r z)) i)
  (trans (coord-short (take n r) short i) (at (truncate n r z) (toℕ i)))
  where
  import Data.Nat.Properties as ℕP
  short : length (take n r) ≤ n
  short = subst (_≤ n) (sym (length-take n r)) (ℕP.m⊓n≤m n (length r))
  truncate : ∀ d r → (∀ i → d ≤ i → coeff r i ≡ 0#) → take d r ≈ₚ r
  truncate zero r z = coeffs λ i → sym (z i z≤n)
  truncate (suc d) [] z = ≈-refl
  truncate (suc d) (c ∷ r) z = cons-cong refl (truncate d r (λ i le → z (suc i) (s≤s le)))

length-Xpow : ∀ j → length (Xpow j) ≡ suc j
length-Xpow zero = refl
length-Xpow (suc j) = cong suc (length-Xpow j)

coeff-Xpow : ∀ (i j : Fin n) → coeff (Xpow (toℕ j)) (toℕ i) ≡ I i j
coeff-Xpow = go
  where
  go : ∀ {d} (i j : Fin d) → coeff (Xpow (toℕ j)) (toℕ i) ≡ I i j
  go F.zero F.zero = refl
  go F.zero (F.suc j) = refl
  go (F.suc i) F.zero = refl
  go (F.suc i) (F.suc j) = go i j

coord-Xpow : ∀ (i j : Fin n) → coord (Xpow (toℕ j)) i ≡ I i j
coord-Xpow i j = trans (coord-short (Xpow (toℕ j))
  (subst (_≤ n) (sym (length-Xpow (toℕ j))) (FP.toℕ<n j)) i) (coeff-Xpow i j)
  where import Data.Fin.Properties as FP

column : ∀ p i j → ev p i j ≡ coord (p *ₚ Xpow (toℕ j)) i
column p i j = sym (trans (coord-* p (Xpow (toℕ j)) i)
  (trans (sum-cong-≋ {n} (λ l → cong (ev p i l *_) (coord-Xpow l j))) (delta-right j (ev p i))))

------------------------------------------------------------------------
-- Division by f.

private
  low : ∀ k → ℕ → Vec R k
  low zero j = []
  low (suc k) j = g j ∷ low k (suc j)

  tail-low : ∀ k j → tail-poly k j ≡ toList (low k j) ++ (1# ∷ [])
  tail-low zero j = refl
  tail-low (suc k) j = cong (g j ∷_) (tail-low k (suc j))

  module M = Monogenic Ring (low n 0)

  length-toList : ∀ {k} (v : Vec R k) → length (toList v) ≡ k
  length-toList [] = refl
  length-toList (x ∷ v) = cong suc (length-toList v)

record Reduction (p : Poly) : Set where
  constructor reduced
  field
    remainder quotient : Poly
    short : length remainder ≤ n
    equation : p ≈ₚ remainder +ₚ monic *ₚ quotient

reduction : ∀ p → Reduction p
reduction p = from (M.norm-correct p)
  where
  import Data.Nat.Properties as ℕP
  from : M._≈ᵖ_ p (toList (M.norm p)) → Reduction p
  from (M.cong-by w e) = reduced (toList (M.norm p)) w (ℕP.≤-reflexive (length-toList (M.norm p)))
    (subst (λ f → p ≈ₚ toList (M.norm p) +ₚ f *ₚ w) (sym (tail-low n 0)) e)

coord-multiple : ∀ w i → coord (monic *ₚ w) i ≡ 0#
coord-multiple w i = trans (coord-* monic w i)
  (trans (sum-cong-≋ {n} (λ l → trans (cong (_* coord w l) (ev-monic i l)) (K.zeroˡ _))) (sum-zero n))

coord-mod : ∀ {p r w} → p ≈ₚ r +ₚ monic *ₚ w → ∀ i → coord p i ≡ coord r i
coord-mod {p} {r} {w} e i = trans (coord-cong e i)
  (trans (coord-+ r (monic *ₚ w) i) (trans (cong (coord r i +_) (coord-multiple w i)) (K.+-identityʳ _)))

private
  zero-short : ∀ r d → length r ≤ d → (∀ (i : Fin d) → coeff r (toℕ i) ≡ 0#) → r ≈ₚ []
  zero-short [] d _ z = ≈-refl
  zero-short (a ∷ r) (suc d) (s≤s le) z = coeffs λ
    { zero → z F.zero
    ; (suc k) → at (zero-short r d le (λ i → z (F.suc i))) k }

coord-zero : ∀ p → (∀ i → coord p i ≡ 0#) → monic ∣ p
coord-zero p z = from (reduction p)
  where
  from : Reduction p → monic ∣ p
  from (reduced r w s e) = divides w (≈-trans e
    (≈-trans (Q.+-cong (zero-short r n s (λ i → trans (sym (coord-short r s i))
                 (trans (sym (coord-mod {p} {r} {w} e i)) (z i)))) (≈-refl {monic *ₚ w}))
    (≈-trans (Q.+-identityˡ (monic *ₚ w)) (Q.*-comm monic w))))
