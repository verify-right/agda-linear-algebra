{-# OPTIONS --safe --without-K #-}
-- The discriminant of the power basis.
--
-- Let f be monic of degree n = m + 1 with companion matrix C, and
-- Tr p = tr p(C) the trace of R[X]/(f). Over any commutative ring:
--   * `dual-row`: the Horner tails T_j of f give the basis dual to
--     1, X, …, X^m for λ = the coefficient of X^m;
--   * `euler-trace`: Tr p = λ(p·f′);
--   * `disc-res`: disc = det (Tr(X^i X^j)) = δ·Res(f, f′), where
--     δ = det (λ(X^(i+j))) = (−1)^(n(n−1)/2) (`δ`, `δ-square`).
-- Over a discrete field (`Field`):
--   * `disc≢0⇒coprime`, `coprime⇒disc≢0`: disc ≠ 0 iff f and f′ are coprime.
-- f need not split.
-- Reference: J.-P. Serre, Local Fields, GTM 67, Springer, 1979, Chapter III,
--   §6, Lemma 2 (Euler's formula); S. Lang, Algebra, rev. 3rd ed.,
--   Chapter VI, §5.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `traceForm_dualBasis_powerBasis_eq` (Mathlib/RingTheory/Trace/Basic.lean
--   and Mathlib/RingTheory/DedekindDomain/Different.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
module Matrix.PowerBasisDiscriminant {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m : ℕ) (g : ℕ → R)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.Derivative isRing using (_′)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ; inject₁)
open import Data.Fin.Properties using (toℕ-fromℕ; toℕ-fromℕ<; toℕ<n; toℕ-inject₁; toℕ-injective)
open import Data.Product.Base using (∃)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Polynomial.ListRing (record { isCommutativeRing = isRing }) using (X-shift)
open import Matrix.CompanionCharPoly isRing using (punchIn-last)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂; subst)
open import Matrix.Resultant isRing m g
open import Matrix.ResultantBridge isRing m g
import Matrix.Companion as Companion
open Companion Ring m g using (C; n)
open import Matrix.Evaluation isRing C
open import Matrix.Determinant Ring using (det; det-mul; det-cong)
open import Matrix.LaplaceFirstRow Ring using (ep; minor; det-first-row)
open import Matrix.Determinant.Triangular Ring using (upper)
open import Matrix.Base (CommutativeRing.semiring Ring) using (sum; sum-cong-≋; sum-zero; delta-left; delta-right)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (∑-distrib-+)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; :-_)
import Polynomial.IntegerSolver polyRing as S
private
  module K = CommutativeRing Ring
  module Q = CommutativeRing polyRing

last : Fin n
last = fromℕ m

-- λ(p): the coefficient of X^m in p mod f.
lead : Poly → R
lead p = coord p last

tr : Poly → R
tr p = sum {n} (λ i → ev p i i)

private
  X¹ : Poly
  X¹ = Xpow 1

  ev-X : ev X¹ ≋ C
  ev-X i j = trans (cong₂ _+_ (K.zeroˡ (I i j))
      (sum-cong-≋ {n} (λ l → cong (C i l *_) (trans (ev-const 1# l j) (K.*-identityˡ _)))))
    (trans (K.+-identityˡ _) (delta-right j (C i)))

  -- C commutes with p(C).
  C-comm : ∀ p → C ∙ ev p ≋ ev p ∙ C
  C-comm p i j = trans (sym (∙-cong {A = ev X¹} {A′ = C} {B = ev p} {B′ = ev p} ev-X (λ _ _ → refl) i j))
    (trans (sym (ev-* X¹ p i j))
    (trans (ev-cong (Q.*-comm X¹ p) i j)
    (trans (ev-* p X¹ i j) (∙-cong {A = ev p} {A′ = ev p} {B = ev X¹} {B′ = C} (λ _ _ → refl) ev-X i j))))

  sh-pred : ∀ (J′ J l : Fin n) → toℕ J′ ≡ suc (toℕ J) → Companion.sh Ring m g I J′ l ≡ I J l
  sh-pred (F.suc i) J l e = cong (λ x → I x l)
    (toℕ-injective (trans (toℕ-inject₁ i) (ℕP.suc-injective e)))

------------------------------------------------------------------------
-- The dual basis.

-- The last row of T_J(C) is e_J.
dual-row : ∀ k (J : Fin n) → toℕ J ℕ.+ k ≡ m → ∀ l → ev (tail-poly k (suc (toℕ J))) last l ≡ I J l
dual-row zero J e l = trans (ev-const 1# last l) (trans (K.*-identityˡ _) (cong (λ x → I x l) (sym J≡)))
  where
  J≡ : J ≡ last
  J≡ = toℕ-injective (trans (sym (ℕP.+-identityʳ _)) (trans e (sym (toℕ-fromℕ m))))
dual-row (suc k) J e l = trans (cong (g j * I last l +_) row) (cancel (I J l))
  where
  j = suc (toℕ J)
  e′ : j ℕ.+ k ≡ m
  e′ = trans (sym (ℕP.+-suc (toℕ J) k)) e
  j<n : j < n
  j<n = s≤s (subst (j ≤_) e′ (ℕP.m≤m+n j k))
  J′ = F.fromℕ< j<n
  J′≡ : toℕ J′ ≡ j
  J′≡ = toℕ-fromℕ< j<n
  p = tail-poly k (suc j)
  IH : ∀ t → ev p last t ≡ I J′ t
  IH t = subst (λ x → ev (tail-poly k (suc x)) last t ≡ I J′ t) J′≡ (dual-row k J′ (trans (cong (ℕ._+ k) J′≡) e′) t)
  row : (C ∙ ev p) last l ≡ I J l + - g j * I last l
  row = trans (C-comm p last l) (trans (sum-cong-≋ {n} (λ t → cong (_* C t l) (IH t)))
    (trans (delta-left J′ (λ t → C t l))
    (cong₂ _+_ (sh-pred J′ J l J′≡) (cong (λ x → - g x * I last l) J′≡))))
  cancel : ∀ y → g j * I last l + (y + - g j * I last l) ≡ y
  cancel y = solve 3 (λ x y d → x :* d :+ (y :+ (:- x) :* d) := y) refl (g j) y (I last l)

tail : Fin n → Poly
tail J = tail-poly (m ℕ.∸ toℕ J) (suc (toℕ J))

private
  tail-row : ∀ J l → ev (tail J) last l ≡ I J l
  tail-row J = dual-row (m ℕ.∸ toℕ J) J (ℕP.m+[n∸m]≡n (ℕP.≤-pred (toℕ<n J)))

-- λ(T_J·v) is the coefficient J of v.
dual : ∀ J v → lead (tail J *ₚ v) ≡ coord v J
dual J v = trans (coord-* (tail J) v last)
  (trans (sum-cong-≋ {n} (λ t → cong (_* coord v t) (tail-row J t))) (delta-left J (coord v)))

------------------------------------------------------------------------
-- Euler's formula Tr p = λ(p·f′).

private
  partial-trace : ∀ p k j (f : Fin k → Fin n) → (∀ i → toℕ (f i) ≡ j ℕ.+ toℕ i) → j ℕ.+ k ≡ n →
    sum {k} (λ i → ev p (f i) (f i)) ≡ lead (p *ₚ Xpow j *ₚ tail-poly k j ′)
  partial-trace p zero j f _ _ = sym (coord-cong {p *ₚ Xpow j *ₚ const 1# ′} {[]} vanishes last)
    where
    vanishes : p *ₚ Xpow j *ₚ const 1# ′ ≈ₚ []
    vanishes = Q.trans (Q.*-congˡ {p *ₚ Xpow j} {const 1# ′} {[]} (coeffs λ { zero → refl ; (suc d) → refl }))
      (Q.zeroʳ (p *ₚ Xpow j))
  partial-trace p (suc k) j f at-f e = trans (cong₂ _+_ head rest)
    (trans (sym (coord-+ (T *ₚ (p *ₚ Xpow j)) (p *ₚ Xpow (suc j) *ₚ T ′) last))
    (coord-cong {T *ₚ (p *ₚ Xpow j) +ₚ p *ₚ Xpow (suc j) *ₚ T ′} {p *ₚ Xpow j *ₚ (T +ₚ (0# ∷ T ′))} (≈-sym regroup) last))
    where
    T = tail-poly k (suc j)
    J = f F.zero
    J≡ : toℕ J ≡ j
    J≡ = trans (at-f F.zero) (ℕP.+-identityʳ j)
    e′ : suc j ℕ.+ k ≡ n
    e′ = trans (sym (ℕP.+-suc j k)) e
    tail≡ : tail J ≡ T
    tail≡ = cong₂ (λ a b → tail-poly a (suc b)) (trans (cong (m ℕ.∸_) J≡)
      (trans (cong (ℕ._∸ j) (sym (ℕP.suc-injective e′))) (ℕP.m+n∸m≡n j k))) J≡
    head : ev p J J ≡ lead (T *ₚ (p *ₚ Xpow j))
    head = trans (column p J J) (trans (sym (dual J (p *ₚ Xpow (toℕ J))))
      (cong₂ (λ t a → lead (t *ₚ (p *ₚ Xpow a))) tail≡ J≡))
    rest : sum {k} (λ i → ev p (f (F.suc i)) (f (F.suc i))) ≡ lead (p *ₚ Xpow (suc j) *ₚ T ′)
    rest = partial-trace p k (suc j) (λ i → f (F.suc i)) (λ i → trans (at-f (F.suc i)) (ℕP.+-suc j (toℕ i))) e′
    regroup : p *ₚ Xpow j *ₚ (T +ₚ (0# ∷ T ′)) ≈ₚ T *ₚ (p *ₚ Xpow j) +ₚ p *ₚ Xpow (suc j) *ₚ T ′
    regroup = Q.trans (Q.*-congˡ {p *ₚ Xpow j} (Q.+-cong (≈-refl {T}) (≈-sym (X-shift (T ′)))))
      (Q.trans (S.solve 5 (λ p q t x d → p S.:* q S.:* (t S.:+ x S.:* d) S.:= t S.:* (p S.:* q) S.:+ p S.:* (x S.:* q) S.:* d)
        ≈-refl p (Xpow j) T X (T ′))
      (Q.+-cong (≈-refl {T *ₚ (p *ₚ Xpow j)}) (Q.*-congʳ {T ′} (Q.*-congˡ {p} (X-shift (Xpow j))))))

euler-trace : ∀ p → tr p ≡ lead (p *ₚ monic ′)
euler-trace p = trans (partial-trace p n 0 (λ i → i) (λ i → refl) refl)
  (coord-cong {p *ₚ const 1# *ₚ monic ′} {p *ₚ monic ′} (Q.*-congʳ {monic ′} (Q.*-identityʳ p)) last)

------------------------------------------------------------------------
-- Anti-triangular determinants.

δ : ℕ → R
δ zero = 1#
δ (suc k) = ep (suc k) * δ k

private
  neg-square : ∀ x → - x * - x ≡ x * x
  neg-square x = solve 1 (λ x → (:- x) :* (:- x) := x :* x) refl x

ep-square : ∀ k → ep k * ep k ≡ 1#
ep-square zero = K.*-identityˡ 1#
ep-square (suc k) = trans (neg-square (ep k)) (ep-square k)

δ-square : ∀ k → δ k * δ k ≡ 1#
δ-square zero = K.*-identityˡ 1#
δ-square (suc k) = trans (solve 2 (λ a b → a :* b :* (a :* b) := a :* a :* (b :* b)) refl (ep (suc k)) (δ k))
  (trans (cong₂ _*_ (ep-square (suc k)) (δ-square k)) (K.*-identityˡ 1#))

det-anti : ∀ k (A : Fin (suc k) → Fin (suc k) → R) →
  (∀ i t → toℕ i ℕ.+ toℕ t < k → A i t ≡ 0#) → (∀ i t → toℕ i ℕ.+ toℕ t ≡ k → A i t ≡ 1#) → det A ≡ δ k
det-anti zero A _ one = trans (upper A (λ { F.zero F.zero () }))
  (trans (K.*-identityʳ _) (one F.zero F.zero refl))
det-anti (suc k) A zeros ones = trans (det-first-row A)
  (trans (sum-cong-≋ {suc (suc k)} (λ a → trans (cong (λ x → ep (toℕ a) * (x * det (minor a A))) (row a))
      (solve 3 (λ e i d → e :* (i :* d) := i :* (e :* d)) refl (ep (toℕ a)) (I top a) (det (minor a A)))))
  (trans (delta-left top (λ a → ep (toℕ a) * det (minor a A)))
    (cong₂ (λ x y → ep x * y) (toℕ-fromℕ (suc k))
      (det-anti k (minor top A)
        (λ i t lt → trans (col i t) (zeros (F.suc i) (inject₁ t)
          (s≤s (subst (λ x → toℕ i ℕ.+ x < k) (sym (toℕ-inject₁ t)) lt))))
        (λ i t eq → trans (col i t) (ones (F.suc i) (inject₁ t)
          (cong suc (trans (cong (toℕ i ℕ.+_) (toℕ-inject₁ t)) eq))))))))
  where
  top = fromℕ (suc k)
  col : ∀ i t → minor top A i t ≡ A (F.suc i) (inject₁ t)
  col i t = cong (A (F.suc i)) (punchIn-last t)
  unit-row : ∀ d (v : Fin (suc d) → R) → (∀ t → toℕ t < d → v t ≡ 0#) → (∀ t → toℕ t ≡ d → v t ≡ 1#) →
    ∀ t → v t ≡ I (fromℕ d) t
  unit-row zero v _ o F.zero = o F.zero refl
  unit-row (suc d) v z o F.zero = z F.zero (s≤s z≤n)
  unit-row (suc d) v z o (F.suc t) = unit-row d (λ t → v (F.suc t))
    (λ t lt → z (F.suc t) (s≤s lt)) (λ t eq → o (F.suc t) (cong suc eq)) t
  row : ∀ a → A F.zero a ≡ I top a
  row = unit-row (suc k) (A F.zero) (zeros F.zero) (ones F.zero)

------------------------------------------------------------------------
-- The discriminant.

-- Tr(X^i X^j), the trace of C^i C^j.
gram : Fin n → Fin n → R
gram i j = tr (Xpow (toℕ i) *ₚ Xpow (toℕ j))

disc : R
disc = det gram

private
  -- λ(X^(i+t)).
  hankel : Fin n → Fin n → R
  hankel i t = ev (Xpow (toℕ i)) last t

  Xpow-+ : ∀ a b → Xpow a *ₚ Xpow b ≈ₚ Xpow (a ℕ.+ b)
  Xpow-+ zero b = Q.*-identityˡ (Xpow b)
  Xpow-+ (suc a) b = Q.trans (Q.*-congʳ {Xpow b} (≈-sym (X-shift (Xpow a))))
    (Q.trans (Q.*-assoc X (Xpow a) (Xpow b))
    (Q.trans (Q.*-congˡ {X} (Xpow-+ a b)) (X-shift (Xpow (a ℕ.+ b)))))

  hankel-low : ∀ i t (le : toℕ i ℕ.+ toℕ t ≤ m) → hankel i t ≡ I last (F.fromℕ< (s≤s le))
  hankel-low i t le = trans (column (Xpow (toℕ i)) last t)
    (trans (coord-cong {Xpow (toℕ i) *ₚ Xpow (toℕ t)} {Xpow (toℕ (F.fromℕ< (s≤s le)))}
      (Q.trans (Xpow-+ (toℕ i) (toℕ t)) (Q.reflexive (cong Xpow (sym (toℕ-fromℕ< (s≤s le)))))) last)
    (coord-Xpow last (F.fromℕ< (s≤s le))))

  off : ∀ {d} (a b : Fin d) → toℕ b < toℕ a → I a b ≡ 0#
  off (F.suc a) F.zero _ = refl
  off (F.suc a) (F.suc b) (s≤s lt) = off a b lt

  det-hankel : det hankel ≡ δ m
  det-hankel = det-anti m hankel
    (λ i t lt → trans (hankel-low i t (ℕP.<⇒≤ lt))
      (off last _ (subst₂ _<_ (sym (toℕ-fromℕ< (s≤s (ℕP.<⇒≤ lt)))) (sym (toℕ-fromℕ m)) lt)))
    (λ i t eq → trans (hankel-low i t (ℕP.≤-reflexive eq))
      (trans (cong (I last) (toℕ-injective (trans (toℕ-fromℕ< (s≤s (ℕP.≤-reflexive eq))) (trans eq (sym (toℕ-fromℕ m))))))
        (diag last)))
    where
    open P using (subst₂)
    diag : ∀ {d} (a : Fin d) → I a a ≡ 1#
    diag F.zero = refl
    diag (F.suc a) = diag a

  gram-factor : gram ≋ hankel ∙ ev (monic ′)
  gram-factor i j = trans (euler-trace (Xpow (toℕ i) *ₚ Xpow (toℕ j)))
    (trans (coord-cong {Xpow (toℕ i) *ₚ Xpow (toℕ j) *ₚ monic ′} {Xpow (toℕ i) *ₚ (monic ′ *ₚ Xpow (toℕ j))}
      (Q.trans (Q.*-assoc (Xpow (toℕ i)) (Xpow (toℕ j)) (monic ′))
        (Q.*-congˡ {Xpow (toℕ i)} (Q.*-comm (Xpow (toℕ j)) (monic ′)))) last)
    (trans (coord-* (Xpow (toℕ i)) (monic ′ *ₚ Xpow (toℕ j)) last)
    (sum-cong-≋ {n} (λ t → cong (hankel i t *_) (sym (column (monic ′) t j))))))

disc-res : disc ≡ δ m * res (monic ′)
disc-res = trans (det-cong {M = gram} {N = hankel ∙ ev (monic ′)} gram-factor)
  (trans (det-mul hankel (ev (monic ′))) (cong (_* res (monic ′)) det-hankel))

res-disc : res (monic ′) ≡ δ m * disc
res-disc = sym (trans (cong (δ m *_) disc-res) (trans (sym (K.*-assoc _ _ _))
  (trans (cong (_* res (monic ′)) (δ-square m)) (K.*-identityˡ _))))

------------------------------------------------------------------------
-- Over a discrete field.

module Field
  (_≟_ : DecidableEquality R)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

  open import Algebra.Polynomial.Congruence isRing using (Coprime)
  import Matrix.ResultantBridgeCriterion isRing _≟_ inverse 1≢0 m g as Criterion

  disc≢0⇒coprime : disc ≢ 0# → Coprime monic (monic ′)
  disc≢0⇒coprime nz = Criterion.res≢0⇒coprime (λ z → nz (trans disc-res (trans (cong (δ m *_) z) (K.zeroʳ _))))

  coprime⇒disc≢0 : Coprime monic (monic ′) → disc ≢ 0#
  coprime⇒disc≢0 c z = Criterion.coprime⇒res≢0 c (trans res-disc (trans (cong (δ m *_) z) (K.zeroʳ _)))
