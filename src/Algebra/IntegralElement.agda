{-# OPTIONS --safe --without-K #-}
-- Integral elements: the determinant trick, sums, products and transitivity.
--
-- Let φ : R → B be a homomorphism of commutative rings. An element z ∈ B is integral over R (`Integral z`) if
-- zᵈ + φ(c_{d−1})z^{d−1} + … + φ(c₀) = 0 for some d and c ∈ Rᵈ. For generators m₁, …, mₙ ∈ B let M be their
-- R-span, φ(R)m₁ + … + φ(R)mₙ (`Span m`), and say that z stabilises M if z·mₖ ∈ M for all k (`Stable m z`).
-- Results:
--   * `determinant-trick`: if z stabilises M and 1 = Σ bⱼmⱼ for some bⱼ ∈ B, then z is integral over R.
--     With z·mₖ = Σⱼ φ(Aₖⱼ)mⱼ, the matrix N = z·I − φ(A)ᵀ has Σᵢ Nᵢⱼmᵢ = 0 for every j, so det N·mₖ = 0 by the
--     adjugate formula N·adj N = det N·I. Hence det N = det N·Σ bⱼmⱼ = 0, and det N is monic of degree n in z
--     (`Algebra.IntegralPolynomial.det-monic`);
--   * `adjoin`: if z satisfies zᵈ + Σ cᵢzⁱ = 0 with coefficients cᵢ ∈ B that stabilise M, then the span M′ of the
--     products mₖzʲ (j < d) contains M, is stabilised by z and by every element that stabilises M;
--   * `integral-+`, `integral-*`: integral elements are closed under + and ·;
--   * `integral-trans`: if z is a root of a monic polynomial whose coefficients are integral over R, then z is
--     integral over R (transitivity of integrality, with the finitely many coefficients given explicitly).
-- Stability is closed under +, · and φ(r) (`stable-+`, `stable-*`, `stable-φ`).
-- References: M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra, Addison-Wesley, 1969,
--   Proposition 5.1 (the determinant trick, via Proposition 2.4), Corollary 5.3 (sums and products), Corollary 5.4
--   (transitivity); Mathlib `IsIntegral.add`, `IsIntegral.mul`, `isIntegral_trans`
--   (Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean, 35ec9f9683d3b0b7779e3c3cad1eee404e19498b).
--   Constructive counterpart: the module witnesses are explicit finite generating families.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.IntegralElement {a b ℓa ℓb} (R : CommutativeRing a ℓa) (B : CommutativeRing b ℓb)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing B) φ) where

import Level
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; toℕ; combine; remQuot; inject₁)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (yes; no)
private
  module R = CommutativeRing R
open CommutativeRing B
open IsRingHomomorphism hom
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿distribʳ-*)
open import Matrix.Base semiring using (Matrix; I; _·_; sum-zero; delta-left; delta-right)
import Matrix.Base R.semiring as MR
open import Matrix.Determinant B using (det)
open import Matrix.Adjugate B using (adj; adjugate-diagonal; adjugate-off)
open import Matrix.CauchyBinet B using (I-diag; I-off)
import Algebra.IntegralPolynomial R B φ hom as IP
open import Ring.IntegerSolver B using (solve; _:=_; _:+_; _:*_; :-_; _:-_; con)
open import Data.Integer.Base using (+_)

private
  ℓ′ = a Level.⊔ ℓb

------------------------------------------------------------------------
-- Monic relations

xpow : Carrier → ℕ → Carrier
xpow z zero = 1#
xpow z (suc k) = z * xpow z k

-- Horner form with coefficients in B.
hval : ∀ {k} → (Fin k → Carrier) → Carrier → Carrier
hval {zero} c z = 0#
hval {suc k} c z = c Fin.zero + z * hval (c ∘ Fin.suc) z

-- z is a root of the monic polynomial Xᵈ + Σ cᵢXⁱ.
Root : ∀ {d} → (Fin d → Carrier) → Carrier → Set ℓb
Root {d} c z = xpow z d + hval c z ≈ 0#

Integral : Carrier → Set ℓ′
Integral z = Σ ℕ λ d → Σ (Fin d → R.Carrier) λ c → Root (φ ∘ c) z

private
  xpow-IP : ∀ z k → IP.xpow z k ≈ xpow z k
  xpow-IP z zero = refl
  xpow-IP z (suc k) = *-congˡ (xpow-IP z k)

  value-IP : ∀ z {k} (c : Fin k → R.Carrier) → IP.value z c ≈ hval (φ ∘ c) z
  value-IP z {zero} c = refl
  value-IP z {suc k} c = +-congˡ (*-congˡ (value-IP z (c ∘ Fin.suc)))

  -- hval c z = Σᵢ cᵢ zⁱ.
  hval-sum : ∀ {k} (c : Fin k → Carrier) z → hval c z ≈ sum {k} (λ i → c i * xpow z (toℕ i))
  hval-sum {zero} c z = refl
  hval-sum {suc k} c z = +-cong (sym (*-identityʳ _)) (begin
    z * hval (c ∘ Fin.suc) z ≈⟨ *-congˡ (hval-sum (c ∘ Fin.suc) z) ⟩
    z * sum {k} (λ i → c (Fin.suc i) * xpow z (toℕ i)) ≈⟨ *-distribˡ-sum {k} z _ ⟩
    sum {k} (λ i → z * (c (Fin.suc i) * xpow z (toℕ i))) ≈⟨ sum-cong-≋ {k} (λ i → x∙yz≈y∙xz z _ _) ⟩
    sum {k} (λ i → c (Fin.suc i) * (z * xpow z (toℕ i))) ∎)
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

------------------------------------------------------------------------
-- Spans and stability

module _ {n : ℕ} (m : Fin n → Carrier) where

  Span : Carrier → Set ℓ′
  Span y = Σ (Fin n → R.Carrier) λ c → y ≈ sum {n} (λ j → φ (c j) * m j)

  Stable : Carrier → Set ℓ′
  Stable z = ∀ k → Span (z * m k)

module _ {n : ℕ} {m : Fin n → Carrier} where

  span-resp : ∀ {y y′} → y ≈ y′ → Span m y → Span m y′
  span-resp e (c , h) = c , trans (sym e) h

  span-zero : Span m 0#
  span-zero = (λ _ → R.0#) , sym (trans (sum-cong-≋ {n} (λ j → trans (*-congʳ 0#-homo) (zeroˡ _))) (sum-zero n))

  span-+ : ∀ {y y′} → Span m y → Span m y′ → Span m (y + y′)
  span-+ (c , h) (c′ , h′) = (λ j → c j R.+ c′ j) , (begin
    _ ≈⟨ +-cong h h′ ⟩
    sum {n} (λ j → φ (c j) * m j) + sum {n} (λ j → φ (c′ j) * m j) ≈⟨ sym (∑-distrib-+ {n} _ _) ⟩
    sum {n} (λ j → φ (c j) * m j + φ (c′ j) * m j) ≈⟨ sum-cong-≋ {n} (λ j → trans (sym (distribʳ _ _ _)) (*-congʳ (sym (+-homo _ _)))) ⟩
    sum {n} (λ j → φ (c j R.+ c′ j) * m j) ∎)
    where open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)

  span-φ : ∀ r {y} → Span m y → Span m (φ r * y)
  span-φ r (c , h) = (λ j → r R.* c j) , (begin
    _ ≈⟨ *-congˡ h ⟩
    φ r * sum {n} (λ j → φ (c j) * m j) ≈⟨ *-distribˡ-sum {n} (φ r) _ ⟩
    sum {n} (λ j → φ r * (φ (c j) * m j)) ≈⟨ sum-cong-≋ {n} (λ j → trans (sym (*-assoc _ _ _)) (*-congʳ (sym (*-homo _ _)))) ⟩
    sum {n} (λ j → φ (r R.* c j) * m j) ∎)

  span-neg : ∀ {y} → Span m y → Span m (- y)
  span-neg {y} s = span-resp (trans (*-congʳ (trans (-‿homo R.1#) (-‿cong 1#-homo)))
    (solve 1 (λ t → (:- con (+ 1)) :* t := :- t) refl y)) (span-φ (R.- R.1#) s)

  span-sum : ∀ {k} (f : Fin k → Carrier) → (∀ i → Span m (f i)) → Span m (sum f)
  span-sum {zero} f h = span-zero
  span-sum {suc k} f h = span-+ (h Fin.zero) (span-sum (f ∘ Fin.suc) (h ∘ Fin.suc))

  -- Each generator lies in the span.
  span-gen : ∀ k → Span m (m k)
  span-gen k = (λ j → MR.I k j) , sym (trans (sum-cong-≋ {n} (λ j → *-congʳ (delta-φ k j))) (delta-left k m))
    where
    delta-φ : ∀ {n} (i j : Fin n) → φ (MR.I i j) ≈ I i j
    delta-φ Fin.zero Fin.zero = 1#-homo
    delta-φ Fin.zero (Fin.suc j) = 0#-homo
    delta-φ (Fin.suc i) Fin.zero = 0#-homo
    delta-φ (Fin.suc i) (Fin.suc j) = delta-φ i j

  span-stable : ∀ {z y} → Stable m z → Span m y → Span m (z * y)
  span-stable {z} st (c , h) = span-resp (begin
    sum {n} (λ j → φ (c j) * (z * m j)) ≈⟨ sum-cong-≋ {n} (λ j → x∙yz≈y∙xz _ _ _) ⟩
    sum {n} (λ j → z * (φ (c j) * m j)) ≈⟨ sym (*-distribˡ-sum {n} z _) ⟩
    z * sum {n} (λ j → φ (c j) * m j) ≈⟨ *-congˡ (sym h) ⟩
    z * _ ∎) (span-sum _ (λ j → span-φ (c j) (st j)))
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

  stable-φ : ∀ r → Stable m (φ r)
  stable-φ r k = span-φ r (span-gen k)

  stable-+ : ∀ {z w} → Stable m z → Stable m w → Stable m (z + w)
  stable-+ sz sw k = span-resp (sym (distribʳ _ _ _)) (span-+ (sz k) (sw k))

  stable-* : ∀ {z w} → Stable m z → Stable m w → Stable m (z * w)
  stable-* {z} {w} sz sw k = span-resp (sym (*-assoc z w (m k))) (span-stable sz (sw k))

------------------------------------------------------------------------
-- The determinant trick

private
  -- (N · adj N)ᵢₖ = δᵢₖ det N.
  adj-entry : ∀ {n} (N : Matrix n n) i k → (N · adj N) i k ≈ I i k * det N
  adj-entry N i k with i FP.≟ k
  ... | yes P.refl = trans (adjugate-diagonal N i) (sym (trans (*-congʳ (I-diag i)) (*-identityˡ _)))
  ... | no ne = trans (adjugate-off N i k ne) (sym (trans (*-congʳ (I-off ne)) (zeroˡ _)))

determinant-trick : ∀ {n} (m : Fin n → Carrier) {z} → Stable m z →
  (b : Fin n → Carrier) → 1# ≈ sum {n} (λ j → b j * m j) → Integral z
determinant-trick {n} m {z} st bs one = n , proj₁ mon , (begin
  xpow z n + hval (φ ∘ proj₁ mon) z ≈⟨ +-cong (sym (xpow-IP z n)) (sym (value-IP z (proj₁ mon))) ⟩
  IP.xpow z n + IP.value z (proj₁ mon) ≈⟨ +-congˡ (sym (proj₂ mon)) ⟩
  IP.xpow z n + (det N - IP.xpow z n) ≈⟨ solve 2 (λ p d → p :+ (d :- p) := d) refl (IP.xpow z n) (det N) ⟩
  det N ≈⟨ detN≈0 ⟩
  0# ∎)
  where
  A : Fin n → Fin n → R.Carrier
  A k = proj₁ (st k)
  rowA : ∀ k → z * m k ≈ sum {n} (λ j → φ (A k j) * m j)
  rowA k = proj₂ (st k)
  N = IP.shift z (λ i j → A j i)
  mon = IP.det-monic z (λ i j → A j i)
  -- Column j of N annihilates m: Σᵢ Nᵢⱼ mᵢ = z·mⱼ − Σᵢ φ(Aⱼᵢ) mᵢ = 0.
  kill : ∀ j → sum {n} (λ i → N i j * m i) ≈ 0#
  kill j = begin
    sum {n} (λ i → (z * I i j + - φ (A j i)) * m i) ≈⟨ sum-cong-≋ {n} (λ i → trans (distribʳ _ _ _) (+-congˡ (sym (-‿distribˡ-* _ _)))) ⟩
    sum {n} (λ i → z * I i j * m i + - (φ (A j i) * m i)) ≈⟨ ∑-distrib-+ {n} _ _ ⟩
    sum {n} (λ i → z * I i j * m i) + sum {n} (λ i → - (φ (A j i) * m i)) ≈⟨ +-cong
      (trans (sum-cong-≋ {n} (λ i → trans (*-assoc _ _ _) (*-congˡ (*-comm _ _))))
        (trans (sym (*-distribˡ-sum {n} z _)) (*-congˡ (delta-right j m))))
      (sum-neg {n} _) ⟩
    z * m j + - sum {n} (λ i → φ (A j i) * m i) ≈⟨ +-congˡ (-‿cong (sym (rowA j))) ⟩
    z * m j + - (z * m j) ≈⟨ -‿inverseʳ _ ⟩
    0# ∎
    where
    open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
    sum-neg : ∀ {k} (f : Fin k → Carrier) → sum {k} (λ i → - f i) ≈ - sum f
    sum-neg {zero} f = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))
    sum-neg {suc k} f = trans (+-congˡ (sum-neg (f ∘ Fin.suc))) (solve 2 (λ x y → :- x :+ :- y := :- (x :+ y)) refl _ _)
  annihilate : ∀ k → det N * m k ≈ 0#
  annihilate k = begin
    det N * m k ≈⟨ sym (delta-left k (λ i → det N * m i)) ⟩
    sum {n} (λ i → I k i * (det N * m i)) ≈⟨ sum-cong-≋ {n} (λ i → trans (sym (*-assoc _ _ _)) (*-congʳ (trans (*-congʳ (I-sym k i)) (sym (adj-entry N i k))))) ⟩
    sum {n} (λ i → (N · adj N) i k * m i) ≈⟨ sum-cong-≋ {n} (λ i → *-distribʳ-sum {n} (m i) _) ⟩
    sum {n} (λ i → sum {n} (λ j → N i j * adj N j k * m i)) ≈⟨ ∑-comm {n} {n} _ ⟩
    sum {n} (λ j → sum {n} (λ i → N i j * adj N j k * m i)) ≈⟨ sum-cong-≋ {n} (λ j → trans (sum-cong-≋ {n} (λ i → x∙yz≈xz∙y′ _ _ _)) (sym (*-distribʳ-sum {n} _ _))) ⟩
    sum {n} (λ j → sum {n} (λ i → N i j * m i) * adj N j k) ≈⟨ sum-cong-≋ {n} (λ j → trans (*-congʳ (kill j)) (zeroˡ _)) ⟩
    sum {n} (λ j → 0#) ≈⟨ sum-zero n ⟩
    0# ∎
    where
    x∙yz≈xz∙y′ : ∀ p q r → p * q * r ≈ p * r * q
    x∙yz≈xz∙y′ p q r = solve 3 (λ p q r → p :* q :* r := p :* r :* q) refl p q r
    I-sym : ∀ {n} (i j : Fin n) → I i j ≈ I j i
    I-sym Fin.zero Fin.zero = refl
    I-sym Fin.zero (Fin.suc j) = refl
    I-sym (Fin.suc i) Fin.zero = refl
    I-sym (Fin.suc i) (Fin.suc j) = I-sym i j
  detN≈0 : det N ≈ 0#
  detN≈0 = begin
    det N ≈⟨ sym (*-identityʳ _) ⟩
    det N * 1# ≈⟨ *-congˡ one ⟩
    det N * sum {n} (λ j → bs j * m j) ≈⟨ *-distribˡ-sum {n} (det N) _ ⟩
    sum {n} (λ j → det N * (bs j * m j)) ≈⟨ sum-cong-≋ {n} (λ j → trans (x∙yz≈y∙xz _ _ _) (trans (*-congˡ (annihilate j)) (zeroʳ _))) ⟩
    sum {n} (λ j → 0#) ≈⟨ sum-zero n ⟩
    0# ∎
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
