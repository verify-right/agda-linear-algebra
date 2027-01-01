{-# OPTIONS --safe --without-K #-}
-- Finite sums of 0/1 terms: counting, uniqueness, and partition of a sum.
--
-- Three generic facts used to partition a finite set by a family of subsets.
--   * `squeeze`: if n terms t i ≤ 1 sum to n, each term equals 1.
--   * `sum≤1`, `nested-sum≤1`: if at most one term (or pair of indices) of a 0/1 family is 1, the sum is at most 1.
--   * `count-list`: a 0/1 function on Fin m equal to 1 exactly on a duplicate-free list L sums to length L.
-- `Partition.partition`: let w_i(x) ∈ ℕ be weights with Σ_i w_i(x) = 1 for every x. Then
--   Σ_x φ(x) = Σ_i Σ_x w_i(x) · φ(x) in any commutative monoid, where n · a is n-fold addition.
--   With w_i(x) = [x ∈ A_i] this is the sum over a partition {A_i} of the index set.
-- Reference: these are elementary; the partition of a finite set into fibres is, e.g., R. P. Stanley,
--   Enumerative Combinatorics, Vol. 1, 2nd ed., §1.1.
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s; _+_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
import Data.Fin.Properties as FinP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
import Data.List.Membership.DecPropositional as DM
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.List.Relation.Unary.All using (All)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Function.Base using (_∘_)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using (sum)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≗; ∑-distrib-+)
open import Algebra.FinSumSupport ℕP.+-0-monoid using (sum-single; sum-zeros)

module LinearAlgebra.FiniteSumPartition where

------------------------------------------------------------------------
-- Indicators of decidable propositions.

ind : ∀ {Q : Set} → Dec Q → ℕ
ind (yes _) = 1
ind (no _) = 0

ind≤1 : ∀ {Q : Set} (d : Dec Q) → ind d ≤ 1
ind≤1 (yes _) = s≤s z≤n
ind≤1 (no _) = z≤n

ind-yes : ∀ {Q : Set} (d : Dec Q) → Q → ind d ≡ 1
ind-yes (yes _) _ = refl
ind-yes (no ¬q) q = ⊥-elim (¬q q)

ind-no : ∀ {Q : Set} (d : Dec Q) → ¬ Q → ind d ≡ 0
ind-no (yes q) ¬q = ⊥-elim (¬q q)
ind-no (no _) _ = refl

ind-true : ∀ {Q : Set} (d : Dec Q) → ind d ≡ 1 → Q
ind-true (yes q) _ = q
ind-true (no _) ()

-- Logically equivalent propositions have the same indicator.
ind-iff : ∀ {P Q : Set} (d : Dec P) (d′ : Dec Q) → (P → Q) → (Q → P) → ind d ≡ ind d′
ind-iff (yes p) d′ pq qp = sym (ind-yes d′ (pq p))
ind-iff (no ¬p) d′ pq qp = sym (ind-no d′ (λ q → ¬p (qp q)))

-- The indicator of a disjoint union is the sum of the indicators.
ind-⊎ : ∀ {A B C : Set} (dA : Dec A) (dB : Dec B) (dC : Dec C) →
  (C → A ⊎ B) → (A → C) → (B → C) → ¬ (A × B) → ind dC ≡ ind dA + ind dB
ind-⊎ (yes a) (yes b) dC _ _ _ dis = ⊥-elim (dis (a , b))
ind-⊎ (yes a) (no ¬b) dC _ ac _ _ = ind-yes dC (ac a)
ind-⊎ (no ¬a) (yes b) dC _ _ bc _ = ind-yes dC (bc b)
ind-⊎ (no ¬a) (no ¬b) dC ca _ _ _ = ind-no dC (λ c → [ ¬a , ¬b ] (ca c))
  where
  [_,_] : ∀ {A B : Set} → (A → ⊥) → (B → ⊥) → A ⊎ B → ⊥
  [ f , g ] (inj₁ a) = f a
  [ f , g ] (inj₂ b) = g b

------------------------------------------------------------------------
-- Sums of terms bounded by 1.

sum-≤ : ∀ {n} (t : Fin n → ℕ) → (∀ i → t i ≤ 1) → sum t ≤ n
sum-≤ {zero} t b = z≤n
sum-≤ {suc n} t b = ℕP.+-mono-≤ (b F.zero) (sum-≤ (t ∘ F.suc) (b ∘ F.suc))

head-one : ∀ a r n → a ≤ 1 → r ≤ n → a + r ≡ suc n → a ≡ 1
head-one zero r n _ r≤n eq = ⊥-elim (ℕP.1+n≰n (ℕP.≤-trans (ℕP.≤-reflexive (sym eq)) r≤n))
head-one (suc zero) r n _ _ _ = refl
head-one (suc (suc a)) r n (s≤s ()) _ _

-- n terms at most 1 with sum n are all 1.
squeeze : ∀ {n} (t : Fin n → ℕ) → (∀ i → t i ≤ 1) → sum t ≡ n → ∀ i → t i ≡ 1
squeeze {suc n} t b s F.zero = head-one (t F.zero) (sum (t ∘ F.suc)) n (b F.zero) (sum-≤ (t ∘ F.suc) (b ∘ F.suc)) s
squeeze {suc n} t b s (F.suc i) = squeeze (t ∘ F.suc) (b ∘ F.suc) rest i
  where
  rest : sum (t ∘ F.suc) ≡ n
  rest = ℕP.+-cancelˡ-≡ 1 _ _ (trans (cong (_+ sum (t ∘ F.suc)) (sym (squeeze-head))) s)
    where squeeze-head = head-one (t F.zero) (sum (t ∘ F.suc)) n (b F.zero) (sum-≤ (t ∘ F.suc) (b ∘ F.suc)) s

------------------------------------------------------------------------
-- At most one term equal to 1.

AtMostOne : ∀ {n} → (Fin n → ℕ) → Set
AtMostOne t = ∀ i j → t i ≡ 1 → t j ≡ 1 → i ≡ j

≤1-cases : ∀ a → a ≤ 1 → a ≡ 0 ⊎ a ≡ 1
≤1-cases zero _ = inj₁ refl
≤1-cases (suc zero) _ = inj₂ refl
≤1-cases (suc (suc _)) (s≤s ())

Classified : ∀ {n} → (Fin n → ℕ) → Set
Classified t = sum t ≡ 0 ⊎ Σ _ (λ i → t i ≡ 1 × sum t ≡ 1)

private
  tail-amo : ∀ {n} (t : Fin (suc n) → ℕ) → AtMostOne t → AtMostOne (t ∘ F.suc)
  tail-amo t u i j ti tj = FinP.suc-injective (u (F.suc i) (F.suc j) ti tj)

  -- t 0 = 1 forces the other terms to vanish.
  step-one : ∀ {n} (t : Fin (suc n) → ℕ) → (∀ i → t i ≤ 1) → AtMostOne t → t F.zero ≡ 1 → Classified t
  step-one t b u t0 = inj₂ (F.zero , t0 , trans (cong₂ _+_ t0 tails) refl)
    where
    off : ∀ j → t (F.suc j) ≡ 0
    off j = pick (≤1-cases (t (F.suc j)) (b (F.suc j)))
      where
      pick : t (F.suc j) ≡ 0 ⊎ t (F.suc j) ≡ 1 → t (F.suc j) ≡ 0
      pick (inj₁ z) = z
      pick (inj₂ o) with u F.zero (F.suc j) t0 o
      ... | ()
    tails : sum (t ∘ F.suc) ≡ 0
    tails = sum-zeros (t ∘ F.suc) off

  step-zero : ∀ {n} (t : Fin (suc n) → ℕ) → t F.zero ≡ 0 → Classified (t ∘ F.suc) → Classified t
  step-zero t t0 (inj₁ z) = inj₁ (cong₂ _+_ t0 z)
  step-zero t t0 (inj₂ (i , ti , s)) = inj₂ (F.suc i , ti , trans (cong₂ _+_ t0 s) refl)

  step : ∀ {n} (t : Fin (suc n) → ℕ) → (∀ i → t i ≤ 1) → AtMostOne t → Classified (t ∘ F.suc) →
    t F.zero ≡ 0 ⊎ t F.zero ≡ 1 → Classified t
  step t b u rest (inj₁ z) = step-zero t z rest
  step t b u rest (inj₂ o) = step-one t b u o

classify : ∀ {n} (t : Fin n → ℕ) → (∀ i → t i ≤ 1) → AtMostOne t → Classified t
classify {zero} t b u = inj₁ refl
classify {suc n} t b u =
  step t b u (classify (t ∘ F.suc) (b ∘ F.suc) (tail-amo t u)) (≤1-cases (t F.zero) (b F.zero))

-- If at most one term is 1, the sum is at most 1.
sum≤1 : ∀ {n} (t : Fin n → ℕ) → (∀ i → t i ≤ 1) → AtMostOne t → sum t ≤ 1
sum≤1 t b u = to-≤ (classify t b u)
  where
  to-≤ : Classified t → sum t ≤ 1
  to-≤ (inj₁ z) = ℕP.≤-trans (ℕP.≤-reflexive z) z≤n
  to-≤ (inj₂ (_ , _ , s)) = ℕP.≤-reflexive s

-- A sum equal to 1 has a term equal to 1.
sum≡1⇒term : ∀ {n} (t : Fin n → ℕ) → (∀ i → t i ≤ 1) → AtMostOne t → sum t ≡ 1 → Σ (Fin n) (λ i → t i ≡ 1)
sum≡1⇒term t b u s = from (classify t b u)
  where
  from : Classified t → Σ _ (λ i → t i ≡ 1)
  from (inj₁ z) with trans (sym s) z
  ... | ()
  from (inj₂ (i , ti , _)) = i , ti

-- A family indexed by pairs (e, i) in which at most one entry is 1 has a double sum at most 1. The condition is
-- split into uniqueness of e, and of i for a fixed e, so that no equality of dependent pairs is needed.
nested-sum≤1 : ∀ {N} {S : Fin N → ℕ} (t : (e : Fin N) → Fin (S e) → ℕ) → (∀ e i → t e i ≤ 1) →
  (∀ e i e′ i′ → t e i ≡ 1 → t e′ i′ ≡ 1 → e ≡ e′) →
  (∀ e i i′ → t e i ≡ 1 → t e i′ ≡ 1 → i ≡ i′) →
  sum (λ e → sum (t e)) ≤ 1
nested-sum≤1 {S = S} t b U1 U2 = sum≤1 (λ e → sum (t e)) inner-≤1 outer-amo
  where
  inner-≤1 : ∀ e → sum (t e) ≤ 1
  inner-≤1 e = sum≤1 (t e) (b e) (U2 e)
  outer-amo : AtMostOne (λ e → sum (t e))
  outer-amo e e′ s s′ with sum≡1⇒term (t e) (b e) (U2 e) s | sum≡1⇒term (t e′) (b e′) (U2 e′) s′
  ... | i , ti | i′ , ti′ = U1 e i e′ i′ ti ti′

------------------------------------------------------------------------
-- Counting a duplicate-free list.

module _ {m : ℕ} where
  open DM {A = Fin m} FinP._≟_ using (_∈?_)

  sum-ind-eq : ∀ a → sum (λ (x : Fin m) → ind (x FinP.≟ a)) ≡ 1
  sum-ind-eq a = trans (sum-single (λ x → ind (x FinP.≟ a)) a (λ j j≢a → ind-no (j FinP.≟ a) j≢a))
    (ind-yes (a FinP.≟ a) refl)

  -- The indicator of membership in a duplicate-free list L sums to its length.
  sum-ind-∈ : (L : List (Fin m)) → AllPairs _≢_ L → sum (λ x → ind (x ∈? L)) ≡ length L
  sum-ind-∈ [] _ = sum-zeros (λ x → ind (x ∈? [])) (λ x → ind-no (x ∈? []) (λ ()))
  sum-ind-∈ (a ∷ L) (a∉L AP.∷ dist) =
    trans (sum-cong-≗ pointwise)
      (trans (∑-distrib-+ (λ x → ind (x FinP.≟ a)) (λ x → ind (x ∈? L)))
        (cong₂ _+_ (sum-ind-eq a) (sum-ind-∈ L dist)))
    where
    pointwise : ∀ x → ind (x ∈? (a ∷ L)) ≡ ind (x FinP.≟ a) + ind (x ∈? L)
    pointwise x = ind-⊎ (x FinP.≟ a) (x ∈? L) (x ∈? (a ∷ L)) split (λ eq → here eq) there disjoint
      where
      split : x ∈ (a ∷ L) → x ≡ a ⊎ x ∈ L
      split (here eq) = inj₁ eq
      split (there mem) = inj₂ mem
      disjoint : ¬ (x ≡ a × x ∈ L)
      disjoint (refl , mem) = All.lookup a∉L mem refl

  -- A 0/1 function equal to 1 exactly on a duplicate-free list L sums to length L.
  count-list : (L : List (Fin m)) → AllPairs _≢_ L → (t : Fin m → ℕ) →
    (∀ x → x ∈ L → t x ≡ 1) → (∀ x → x ∉ L → t x ≡ 0) → sum t ≡ length L
  count-list L dist t in-L off-L = trans (sum-cong-≗ (λ x → is-ind x (x ∈? L))) (sum-ind-∈ L dist)
    where
    is-ind : ∀ x → (d : Dec (x ∈ L)) → t x ≡ ind d
    is-ind x (yes mem) = in-L x mem
    is-ind x (no non) = off-L x non

-- A constant factor moves out of a sum of naturals.
sum-mul : ∀ {n} (c : ℕ) (t : Fin n → ℕ) → sum (λ i → c ℕ.* t i) ≡ c ℕ.* sum t
sum-mul {zero} c t = sym (ℕP.*-zeroʳ c)
sum-mul {suc n} c t = trans (cong (c ℕ.* t F.zero +_) (sum-mul c (t ∘ F.suc)))
  (sym (ℕP.*-distribˡ-+ c (t F.zero) (sum (t ∘ F.suc))))

------------------------------------------------------------------------
-- Partition of a sum.

module Partition {c ℓ} (M : CommutativeMonoid c ℓ) where
  open CommutativeMonoid M public renaming (refl to ≈refl; sym to ≈sym; trans to ≈trans)
  import Algebra.Properties.CommutativeMonoid.Sum M as S
  open S public using () renaming (sum to ∑)
  open import Algebra.Properties.Monoid.Mult monoid public using (×-homo-+; ×-homo-1; ×-cong)
    renaming (_×_ to _•_)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- Summing weights before scaling: (Σ w) · a = Σ (w · a).
  sum-• : ∀ {n} (w : Fin n → ℕ) a → sum w • a ≈ S.sum (λ i → w i • a)
  sum-• {zero} w a = ≈refl
  sum-• {suc n} w a = ≈trans (×-homo-+ a (w F.zero) (sum (w ∘ F.suc)))
    (∙-congˡ (sum-• (w ∘ F.suc) a))

  -- Exchange of a triple sum, for a double index (e, i) whose second range depends on e.
  sum-swap : ∀ {N} {S : Fin N → ℕ} {m} (g : (e : Fin N) → Fin (S e) → Fin m → Carrier) →
    S.sum (λ x → S.sum (λ e → S.sum (λ i → g e i x))) ≈ S.sum (λ e → S.sum (λ i → S.sum (λ x → g e i x)))
  sum-swap g = ≈trans (S.∑-comm (λ x e → S.sum (λ i → g e i x)))
    (S.sum-cong-≋ (λ e → S.∑-comm (λ x i → g e i x)))

  -- The fibre decomposition: if the weights w_i(x) sum to 1 over i for each x, then Σ_x φ(x) = Σ_i Σ_x w_i(x) · φ(x).
  partition : ∀ {N} {S : Fin N → ℕ} {m} (w : (e : Fin N) → Fin (S e) → Fin m → ℕ) (φ : Fin m → Carrier) →
    (∀ x → sum (λ e → sum (λ i → w e i x)) ≡ 1) →
    S.sum φ ≈ S.sum (λ e → S.sum (λ i → S.sum (λ x → w e i x • φ x)))
  partition {N} {S} {m} w φ one = begin
    S.sum φ
      ≈⟨ S.sum-cong-≋ pointwise ⟩
    S.sum (λ x → S.sum (λ e → S.sum (λ i → w e i x • φ x)))
      ≈⟨ sum-swap (λ e i x → w e i x • φ x) ⟩
    S.sum (λ e → S.sum (λ i → S.sum (λ x → w e i x • φ x))) ∎
    where
    pointwise : ∀ x → φ x ≈ S.sum (λ e → S.sum (λ i → w e i x • φ x))
    pointwise x = begin
      φ x
        ≈⟨ ≈sym (×-homo-1 (φ x)) ⟩
      1 • φ x
        ≈⟨ ×-cong (sym (one x)) ≈refl ⟩
      sum (λ e → sum (λ i → w e i x)) • φ x
        ≈⟨ sum-• (λ e → sum (λ i → w e i x)) (φ x) ⟩
      S.sum (λ e → sum (λ i → w e i x) • φ x)
        ≈⟨ S.sum-cong-≋ (λ e → sum-• (λ i → w e i x) (φ x)) ⟩
      S.sum (λ e → S.sum (λ i → w e i x • φ x)) ∎
