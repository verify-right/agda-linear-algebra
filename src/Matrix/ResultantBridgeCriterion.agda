{-# OPTIONS --safe --without-K #-}
-- Res(f, p) = 0 exactly when f and p have a common factor.
--
-- Over a discrete field, for monic f of degree m + 1:
--   * `coprime⇒res≢0`: coprime polynomials have Res(f, p) ≠ 0, by
--     u·p ≡ 1 (mod f) and multiplicativity;
--   * `common⇒res≡0`: a common divisor of positive degree gives a nonzero
--     vector in the kernel of p(C), so det p(C) = 0;
--   * `res≡0⇒common`, and the decision `coprime⊎common`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8, Corollary 8.4.
-- Related formalization: Mathlib (35ec9f9683d3b0b7779e3c3cad1eee404e19498b)
--   `Polynomial.resultant_eq_zero_iff`
--   (Mathlib/RingTheory/Polynomial/Resultant/Basic.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Nat.Base as ℕ using (ℕ; suc)
module Matrix.ResultantBridgeCriterion {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality R)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (m : ℕ) (g : ℕ → R)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at)
open import Algebra.Polynomial.Congruence isField using (Coprime; mod)
open import Algebra.Polynomial.ResultantCriterion isField _≟_ inverse 1≢0
open import Data.Fin.Base using (Fin; zero)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Matrix.Resultant isField m g
open import Matrix.ResultantBridge isField m g
open import Matrix.Companion Ring m g using (C; n)
open import Matrix.Evaluation isField C using (ev)
open import Matrix.Base (CommutativeRing.semiring Ring) using (I; sum; sum-cong-≋; sum-zero) renaming (_·_ to _∙′_; ·-assoc to ·-assoc′)
open import Matrix.RowSpanOrder Ring using (adjugate-through; scalar-·)
open import Matrix.Determinant Ring using (det)
import Polynomial.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:-_)
private
  module K = CommutativeRing Ring
  module Q = CommutativeRing polyRing

-- A matrix with a nonzero kernel vector has determinant 0:
-- det A·v = U·(A·v) for the adjugate factor U with U·A = det A·I.
private
  cancel-det : ∀ {k} (A : Fin k → Fin k → R) (v : Fin k → Fin 1 → R) →
    (∀ i j → (A ∙′ v) i j ≡ 0#) → det A ≢ 0# → ∀ i → v i zero ≡ 0#
  cancel-det {k} A v Av≡0 d≢0 i with adjugate-through A
  ... | U , UA = trans (trans (sym (K.*-identityˡ _)) (trans (cong (_* v i zero) (sym d⁻¹)) (K.*-assoc _ _ _)))
    (trans (cong (e *_) (trans (K.*-comm d (v i zero)) (trans (K.*-comm _ _) dv))) (K.zeroʳ e))
    where
    d = det A
    e = proj₁ (inverse d d≢0)
    d⁻¹ : e * d ≡ 1#
    d⁻¹ = trans (K.*-comm e d) (proj₂ (inverse d d≢0))
    Av : Fin k → Fin 1 → R
    Av = A ∙′ v
    UA′ : Fin k → Fin k → R
    UA′ = U ∙′ A
    scaled : Fin k → Fin k → R
    scaled a b = d * I a b
    step₁ : (scaled ∙′ v) i zero ≡ (UA′ ∙′ v) i zero
    step₁ = sum-cong-≋ {k} (λ l → cong (_* v l zero) (sym (UA i l)))
    step₂ : (UA′ ∙′ v) i zero ≡ (U ∙′ Av) i zero
    step₂ = ·-assoc′ U A v i zero
    step₃ : (U ∙′ Av) i zero ≡ 0#
    step₃ = trans (sum-cong-≋ {k} (λ l → trans (cong (U i l *_) (Av≡0 l zero)) (K.zeroʳ _))) (sum-zero k)
    dv : d * v i zero ≡ 0#
    dv = trans (sym (scalar-· d v i zero)) (trans step₁ (trans step₂ step₃))

monic-degree : Degree monic n
monic-degree = degree-at (λ e → 1≢0 (trans (sym (coeff-tail-top n 0)) e))
  (λ i lt → coeff-tail-above n 0 i lt)

private
  -- The laws of Res for an abstract r, so that the determinant stays folded.
  product-one : (r : Poly → R) → (∀ p q → r (p *ₚ q) ≡ r p * r q) → (∀ {p q} → p ≈ₚ q → r p ≡ r q) →
    (∀ p h → r (p +ₚ h *ₚ monic) ≡ r p) → r (const 1#) ≡ 1# →
    ∀ u p w → u *ₚ p +ₚ (-ₚ const 1#) ≈ₚ w *ₚ monic → r u * r p ≡ 1#
  product-one r mul resp reduce one u p w e = trans (sym (mul u p))
    (trans (resp {u *ₚ p} {const 1# +ₚ w *ₚ monic} rearrange) (trans (reduce (const 1#) w) one))
    where
    rearrange : u *ₚ p ≈ₚ const 1# +ₚ w *ₚ monic
    rearrange = ≈-trans (P.solve 2 (λ x o → x := (x :- o) :+ o) ≈-refl (u *ₚ p) (const 1#))
      (≈-trans (Q.+-cong e (≈-refl {const 1#})) (Q.+-comm (w *ₚ monic) (const 1#)))

  nonzero-factor : ∀ x y → x * y ≡ 1# → y ≢ 0#
  nonzero-factor x y e z = 1≢0 (trans (sym e) (trans (cong (x *_) z) (K.zeroʳ x)))

coprime⇒res≢0 : ∀ {p} → Coprime monic p → res p ≢ 0#
coprime⇒res≢0 {p} c = from (coprime⇒invertible c)
  where
  from : Invertible monic p → res p ≢ 0#
  from (u , mod (divides w e)) = nonzero-factor (res u) (res p)
    (product-one res res-mul (λ {p} {q} → res-cong {p} {q}) res-reduce res-one u p w e)

common⇒res≡0 : ∀ {p} → CommonDivisor monic p → res p ≡ 0#
common⇒res≡0 {p} d with common⇒kernel monic-degree d
... | u , f∤u , divides w e with res p ≟ 0#
...   | yes z = z
...   | no nz = ⊥-elim (f∤u (coord-zero u
          (cancel-det (ev p) (λ l _ → coord u l) (λ i _ → kernel i) nz)))
  where
  kernel : ∀ i → sum {n} (λ l → ev p i l * coord u l) ≡ 0#
  kernel i = trans (sym (coord-* p u i))
    (trans (coord-cong {p *ₚ u} {monic *ₚ w}
      (≈-trans (Q.*-comm p u) (≈-trans e (Q.*-comm w monic))) i) (coord-multiple w i))

res≢0⇒coprime : ∀ {p} → res p ≢ 0# → Coprime monic p
res≢0⇒coprime {p} nz with coprime⊎common {monic} {p} monic-degree
... | inj₁ c = c
... | inj₂ d = ⊥-elim (nz (common⇒res≡0 d))

res≡0⇒common : ∀ {p} → res p ≡ 0# → CommonDivisor monic p
res≡0⇒common {p} z with coprime⊎common {monic} {p} monic-degree
... | inj₁ c = ⊥-elim (coprime⇒res≢0 c z)
... | inj₂ d = d
