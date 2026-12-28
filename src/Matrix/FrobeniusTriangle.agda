{-# OPTIONS --safe --without-K #-}
-- Triangle inequality for the squared Frobenius norm over ℚ, without square roots.
--
-- Write ⟨P,Q⟩ = ∑ᵢⱼ PᵢⱼQᵢⱼ and ‖P‖² = ⟨P,P⟩. If a, b > 0, ‖P‖² ≤ a² and ‖Q‖² ≤ b², then
--   ‖P+Q‖² ≤ (a+b)².                                            (`frob-triangle`)
-- Proof: ‖P+Q‖² = ‖P‖² + ‖Q‖² + 2⟨P,Q⟩ and, summing (bPᵢⱼ − aQᵢⱼ)² ≥ 0,
-- 2ab⟨P,Q⟩ ≤ b²‖P‖² + a²‖Q‖² ≤ 2a²b²; cancel the positive factor ab.
-- This is Cauchy–Schwarz in the form used for a rational certificate a ≥ ‖P‖, b ≥ ‖Q‖.
module Matrix.FrobeniusTriangle where

import Algebra.FinSum as FinSum
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Function.Base using (_∘_)
open import Algebra.Properties.CommutativeMonoid.Sum QP.+-0-commutativeMonoid using (∑-distrib-+)
open import Algebra.RationalAMGM using (qsum; qsum-cong; qsum-scale)
import Algebra.RationalOrder as QO
open import Ring.IntegerSolver QP.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; _:-_)

private variable m n : ℕ

Mat : ℕ → ℕ → Set
Mat m n = Fin m → Fin n → ℚ

qsum2 : Mat m n → ℚ
qsum2 f = qsum (λ i → qsum (f i))

ip : Mat m n → Mat m n → ℚ
ip P Q = qsum2 (λ i j → P i j ℚ.* Q i j)

frob : Mat m n → ℚ
frob P = ip P P

qsum-add : ∀ {k} (f g : Fin k → ℚ) → qsum (λ i → f i ℚ.+ g i) ≡ qsum f ℚ.+ qsum g
qsum-add = ∑-distrib-+

qsum-nonneg : ∀ {k} (f : Fin k → ℚ) → (∀ i → 0ℚ ≤ f i) → 0ℚ ≤ qsum f
qsum-nonneg f = FinSum.closed (0ℚ ≤_) QP.+-mono-≤ QP.≤-refl

qsum2-add : (f g : Mat m n) → qsum2 (λ i j → f i j ℚ.+ g i j) ≡ qsum2 f ℚ.+ qsum2 g
qsum2-add f g = trans (qsum-cong (λ i → qsum-add (f i) (g i))) (qsum-add (λ i → qsum (f i)) (λ i → qsum (g i)))

qsum2-scale : ∀ c (f : Mat m n) → qsum2 (λ i j → c ℚ.* f i j) ≡ c ℚ.* qsum2 f
qsum2-scale c f = trans (qsum-cong (λ i → qsum-scale c (f i))) (qsum-scale c (λ i → qsum (f i)))

qsum2-cong : {f g : Mat m n} → (∀ i j → f i j ≡ g i j) → qsum2 f ≡ qsum2 g
qsum2-cong h = qsum-cong (λ i → qsum-cong (h i))

qsum2-nonneg : (f : Mat m n) → (∀ i j → 0ℚ ≤ f i j) → 0ℚ ≤ qsum2 f
qsum2-nonneg f h = qsum-nonneg _ (λ i → qsum-nonneg _ (h i))

-- ‖P+Q‖² = (‖P‖² + ‖Q‖²) + (⟨P,Q⟩ + ⟨P,Q⟩).
frob-add : (P Q : Mat m n) → frob (λ i j → P i j ℚ.+ Q i j) ≡ (frob P ℚ.+ frob Q) ℚ.+ (ip P Q ℚ.+ ip P Q)
frob-add P Q = trans
  (qsum2-cong (λ i j → solve 2 (λ p q → (p :+ q) :* (p :+ q) := (p :* p :+ q :* q) :+ (p :* q :+ p :* q)) refl (P i j) (Q i j)))
  (trans (qsum2-add (λ i j → P i j ℚ.* P i j ℚ.+ Q i j ℚ.* Q i j) (λ i j → P i j ℚ.* Q i j ℚ.+ P i j ℚ.* Q i j))
    (cong₂ ℚ._+_ (qsum2-add (λ i j → P i j ℚ.* P i j) (λ i j → Q i j ℚ.* Q i j))
                 (qsum2-add (λ i j → P i j ℚ.* Q i j) (λ i j → P i j ℚ.* Q i j))))

-- Σ (bP − aQ)² + ab(⟨P,Q⟩+⟨P,Q⟩) = b²‖P‖² + a²‖Q‖².
square-identity : ∀ a b (P Q : Mat m n) →
  qsum2 (λ i j → (b ℚ.* P i j ℚ.- a ℚ.* Q i j) ℚ.* (b ℚ.* P i j ℚ.- a ℚ.* Q i j))
  ℚ.+ a ℚ.* b ℚ.* (ip P Q ℚ.+ ip P Q) ≡ b ℚ.* b ℚ.* frob P ℚ.+ a ℚ.* a ℚ.* frob Q
square-identity {m} {n} a b P Q = trans (cong₂ ℚ._+_ (refl {x = qsum2 T}) step) (trans (sym (qsum2-add T U)) (trans (qsum2-cong pointwise) (trans (qsum2-add B₁ B₂)
  (cong₂ ℚ._+_ (qsum2-scale (b ℚ.* b) (λ i j → P i j ℚ.* P i j)) (qsum2-scale (a ℚ.* a) (λ i j → Q i j ℚ.* Q i j))))))
  where
  T U B₁ B₂ : Mat m n
  T i j = (b ℚ.* P i j ℚ.- a ℚ.* Q i j) ℚ.* (b ℚ.* P i j ℚ.- a ℚ.* Q i j)
  U i j = a ℚ.* b ℚ.* (P i j ℚ.* Q i j ℚ.+ P i j ℚ.* Q i j)
  B₁ i j = b ℚ.* b ℚ.* (P i j ℚ.* P i j)
  B₂ i j = a ℚ.* a ℚ.* (Q i j ℚ.* Q i j)
  step : a ℚ.* b ℚ.* (ip P Q ℚ.+ ip P Q) ≡ qsum2 U
  step = trans (cong (a ℚ.* b ℚ.*_) (sym (qsum2-add (λ i j → P i j ℚ.* Q i j) (λ i j → P i j ℚ.* Q i j))))
    (sym (qsum2-scale (a ℚ.* b) (λ i j → P i j ℚ.* Q i j ℚ.+ P i j ℚ.* Q i j)))
  pointwise : ∀ i j → T i j ℚ.+ U i j ≡ B₁ i j ℚ.+ B₂ i j
  pointwise i j = solve 4 (λ a b p q → (b :* p :- a :* q) :* (b :* p :- a :* q) :+ a :* b :* (p :* q :+ p :* q)
                                             := b :* b :* (p :* p) :+ a :* a :* (q :* q)) refl a b (P i j) (Q i j)

private
  nn-mul : ∀ {x} → 0ℚ ≤ x → ∀ {y z} → y ≤ z → x ℚ.* y ≤ x ℚ.* z
  nn-mul {x} 0≤x = QP.*-monoˡ-≤-nonNeg x {{nonNegative 0≤x}}

-- ‖P‖² ≤ a², ‖Q‖² ≤ b², a,b > 0 ⇒ ‖P+Q‖² ≤ (a+b)².
frob-triangle : ∀ a b (P Q : Mat m n) → 0ℚ < a → 0ℚ < b →
  frob P ≤ a ℚ.* a → frob Q ≤ b ℚ.* b → frob (λ i j → P i j ℚ.+ Q i j) ≤ (a ℚ.+ b) ℚ.* (a ℚ.+ b)
frob-triangle {m} {n} a b P Q 0<a 0<b fP≤ fQ≤ = QP.≤-trans (QP.≤-reflexive (frob-add P Q))
  (QP.≤-trans (QP.+-mono-≤ (QP.+-mono-≤ fP≤ fQ≤) cross) (QP.≤-reflexive
    (solve 2 (λ a b → a :* a :+ b :* b :+ (a :* b :+ a :* b) := (a :+ b) :* (a :+ b)) refl a b)))
  where
  0≤a 0≤b : 0ℚ ≤ _
  0≤a = QP.<⇒≤ 0<a
  0≤b = QP.<⇒≤ 0<b
  X = ip P Q ℚ.+ ip P Q
  0<ab : 0ℚ < a ℚ.* b
  0<ab = QP.positive⁻¹ (a ℚ.* b) {{QP.pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}}}
  S : ℚ
  S = qsum2 (λ i j → (b ℚ.* P i j ℚ.- a ℚ.* Q i j) ℚ.* (b ℚ.* P i j ℚ.- a ℚ.* Q i j))
  0≤S : 0ℚ ≤ S
  0≤S = qsum2-nonneg _ (λ i j → QO.square-nonneg (b ℚ.* P i j ℚ.- a ℚ.* Q i j))
  h1 : a ℚ.* b ℚ.* X ≤ b ℚ.* b ℚ.* frob P ℚ.+ a ℚ.* a ℚ.* frob Q
  h1 = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityˡ _)))
         (QP.≤-trans (QP.+-mono-≤ 0≤S (QP.≤-refl {a ℚ.* b ℚ.* X})) (QP.≤-reflexive (square-identity a b P Q)))
  h2 : b ℚ.* b ℚ.* frob P ℚ.+ a ℚ.* a ℚ.* frob Q ≤ b ℚ.* b ℚ.* (a ℚ.* a) ℚ.+ a ℚ.* a ℚ.* (b ℚ.* b)
  h2 = QP.+-mono-≤ (nn-mul (QO.square-nonneg b) fP≤) (nn-mul (QO.square-nonneg a) fQ≤)
  h3 : a ℚ.* b ℚ.* X ≤ a ℚ.* b ℚ.* (a ℚ.* b ℚ.+ a ℚ.* b)
  h3 = QP.≤-trans h1 (QP.≤-trans h2 (QP.≤-reflexive
    (solve 2 (λ a b → b :* b :* (a :* a) :+ a :* a :* (b :* b) := a :* b :* (a :* b :+ a :* b)) refl a b)))
  cross : X ≤ a ℚ.* b ℚ.+ a ℚ.* b
  cross = QP.*-cancelˡ-≤-pos (a ℚ.* b) {{positive 0<ab}} h3
