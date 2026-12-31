{-# OPTIONS --safe --without-K #-}
-- Prime-power divisibility for ideal powers, and valuations of products and norms.
--
-- Ideal powers Iʲ are those of `Algebra.MinorIdealPower` (`Pow I j`). For a uniformizer π of a domain R
-- (`Algebra.UniformizerValuation.Uniformizer`), v = v_π is defined on nonzero elements. Results:
--   * `pow-mul`: x ∈ Iⁱ and y ∈ Iʲ give xy ∈ Iⁱ⁺ʲ; with I = (p) this is pⁱ ∣ x, pʲ ∣ y ⇒ pⁱ⁺ʲ ∣ xy;
--   * `pow-suc⊆`: Iʲ⁺¹ ⊆ Iʲ;
--   * `valuation-resp`: v(x) = v(y) when x ≈ y, whatever the nonzero proofs;
--   * `norm-valuation`: for a finite free R-algebra (`Algebra.FiniteFree`) and a, b with N(a), N(b) ≠ 0,
--     N(ab) ≠ 0 (`norm-nonzero`, R is a domain) and v(N(ab)) = v(N(a)) + v(N(b)), from N(ab) = N(a)N(b)
--     (`norm-mul`) and `valuation-mul`.
-- The explicit local hypotheses are the uniformizer record (a prime element, decidable divisibility by π and a
-- size that drops on division) and the nonvanishing of the norms.
-- Reference: J.-P. Serre, Local Fields, GTM 67, Springer, 1979, Chapter I, §1 and Chapter III, §1 (norms and
--   valuations); S. Lang, Algebra, rev. 3rd ed., Chapter VI, §5.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.LocalValuation {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (_∘_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (¬_)
open import Algebra.MinorIdealPower R using (Pow; unit; prod₁; zero′; add′; scale′; resp′)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; valuation-mul; valuation-dvd)
import Algebra.FiniteFree R as FF

------------------------------------------------------------------------
-- Ideal powers

pow-mul : ∀ {ι} {I : Carrier → Set ι} {i j x y} → Pow I i x → Pow I j y → Pow I (i ℕ.+ j) (x * y)
pow-mul {x = x} unit q = scale′ x q
pow-mul {y = y} (prod₁ {a = a} {b} a∈ p) q = resp′ (sym (*-assoc a b y)) (prod₁ a∈ (pow-mul p q))
pow-mul {y = y} zero′ q = resp′ (sym (zeroˡ y)) zero′
pow-mul {y = y} (add′ {x = u} {v} p p′) q = resp′ (sym (distribʳ y u v)) (add′ (pow-mul p q) (pow-mul p′ q))
pow-mul {y = y} (scale′ r {u} p) q = resp′ (sym (*-assoc r u y)) (scale′ r (pow-mul p q))
pow-mul {y = y} (resp′ e p) q = resp′ (*-congʳ e) (pow-mul p q)

pow-suc⊆ : ∀ {ι} {I : Carrier → Set ι} {j x} → Pow I (suc j) x → Pow I j x
pow-suc⊆ = go P.refl
  where
  go : ∀ {ι} {I : Carrier → Set ι} {k j x} → k P.≡ suc j → Pow I k x → Pow I j x
  go eq unit with () ← eq
  go {j = zero} eq (prod₁ {a = a} _ _) = unit
  go {j = suc j} P.refl (prod₁ {a = a} a∈ p) = prod₁ a∈ (go P.refl p)
  go eq zero′ = zero′
  go eq (add′ p q) = add′ (go eq p) (go eq q)
  go eq (scale′ r p) = scale′ r (go eq p)
  go eq (resp′ e p) = resp′ e (go eq p)

------------------------------------------------------------------------
-- Valuations

module _ (U : Uniformizer) where

  valuation-resp : ∀ {x y} (x≢0 : ¬ (x ≈ 0#)) (y≢0 : ¬ (y ≈ 0#)) → x ≈ y → valuation U x x≢0 P.≡ valuation U y y≢0
  valuation-resp {x} {y} x≢0 y≢0 e = NP.≤-antisym
    (valuation-dvd U x y x≢0 y≢0 (1# , trans (sym e) (sym (*-identityʳ x))))
    (valuation-dvd U y x y≢0 x≢0 (1# , trans e (sym (*-identityʳ y))))

  module _ {n : ℕ} (T : FF.Table n) where
    private
      norm = FF.norm T
      norm-mul = FF.norm-mul T
      _⊙_ = FF._⊙_ T

    norm-nonzero : ∀ a b → ¬ (norm a ≈ 0#) → ¬ (norm b ≈ 0#) → ¬ (norm (a ⊙ b) ≈ 0#)
    norm-nonzero a b a≢0 b≢0 ab≈0 with Uniformizer.integral U (trans (sym (norm-mul a b)) ab≈0)
    ... | inj₁ h = a≢0 h
    ... | inj₂ h = b≢0 h

    norm-valuation : ∀ a b (a≢0 : ¬ (norm a ≈ 0#)) (b≢0 : ¬ (norm b ≈ 0#)) →
      valuation U (norm (a ⊙ b)) (norm-nonzero a b a≢0 b≢0) P.≡ valuation U (norm a) a≢0 ℕ.+ valuation U (norm b) b≢0
    norm-valuation a b a≢0 b≢0 = P.trans (valuation-resp _ _ (norm-mul a b)) (valuation-mul U _ _ a≢0 b≢0)
