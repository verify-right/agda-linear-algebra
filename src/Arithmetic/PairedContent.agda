{-# OPTIONS --safe --without-K #-}
-- Weighted Cauchy–Binet and the content of products of minor families.
--
-- (1) For A, B : d × k matrices over a commutative ring and weights w : Fin k → R,
--       det(A · diag(w) · Bᵗ) = Σ_K (∏_{b} w_{K_b}) · det A_K · det B_K     (`weighted-cauchy-binet`),
--     summed over d-element column words K (`Σinc`); w = 1 gives `Matrix.Compound.gram-determinant`-type sums.
-- (2) A Bézout gcd of a finite family c is a common divisor g of the family together with
--     a linear combination g = Σ xᵢ cᵢ.  If g is a Bézout gcd of a and h of b, then g·h is a
--     Bézout gcd of the family (aᵣ·bₛ)_{r,s} (`bezout-product`).  Hence
--       gcd_{R,S}(minor_R(A_I) · minor_S(B_I)) = gcd_R(minor_R(A_I)) · gcd_S(minor_S(B_I)).
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology (paired torsion content);
-- the elementary statements here use Cauchy–Binet (Gantmacher, Theory of Matrices, I §2).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.PairedContent {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR hiding (zero)
open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; Σ-syntax; proj₁; proj₂)
open import Data.Vec.Base using (allFin; lookup)
open import Data.Vec.Properties using (lookup-allFin)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Matrix.Base semiring using (Matrix; _·_; sum; sum-cong-≋)
open import Matrix.Determinant CR using (det; det-cong; det-column-scale; ∏)
open import Matrix.Compound CR using (Word; minor; Σinc; Σinc-cong; minor-det; minor-product; minor-transpose)

private variable d k : ℕ

------------------------------------------------------------------------
-- (1) Weighted Cauchy–Binet

-- A diag(w) Bᵗ.
weighted : (A B : Matrix d k) → (Fin k → Carrier) → Matrix d d
weighted A B w i j = sum (λ l → (A i l * w l) * B j l)

weighted-cauchy-binet : (A B : Matrix d k) (w : Fin k → Carrier) →
  det (weighted A B w) ≈
  Σinc (λ K → (minor A (allFin _) K * ∏ (λ b → w (lookup K b))) * minor B (allFin _) K)
weighted-cauchy-binet {d} A B w = begin
  det G
    ≈⟨ det-cong {M = G} (λ a b → reflexive (P.cong₂ G (P.sym (lookup-allFin a)) (P.sym (lookup-allFin b)))) ⟩
  det (λ a b → G (lookup (allFin d) a) (lookup (allFin d) b))
    ≈⟨ sym (minor-det G (allFin d) (allFin d)) ⟩
  minor G (allFin d) (allFin d)
    ≈⟨ minor-product Aw Bt (allFin d) (allFin d) ⟩
  Σinc (λ K → minor Aw (allFin d) K * minor Bt K (allFin d))
    ≈⟨ Σinc-cong (λ K → *-cong (scaled K) (minor-transpose B (allFin d) K)) ⟩
  Σinc (λ K → (minor A (allFin d) K * ∏ (λ b → w (lookup K b))) * minor B (allFin d) K) ∎
  where
  Aw : Matrix _ _
  Aw i l = A i l * w l
  Bt : Matrix _ _
  Bt l j = B j l
  G : Matrix d d
  G = weighted A B w
  -- G = Aw · Bt  (definitionally).
  scaled : ∀ K → minor Aw (allFin d) K ≈ minor A (allFin d) K * ∏ (λ b → w (lookup K b))
  scaled K = begin
    minor Aw (allFin d) K
      ≈⟨ minor-det Aw (allFin d) K ⟩
    det (λ a b → Aw (lookup (allFin d) a) (lookup K b))
      ≈⟨ det-cong {M = λ a b → Aw (lookup (allFin d) a) (lookup K b)}
           (λ a b → *-cong (reflexive (P.cong (λ t → A t (lookup K b)) (lookup-allFin a))) refl) ⟩
    det (λ a b → A a (lookup K b) * w (lookup K b))
      ≈⟨ det-column-scale (λ b → w (lookup K b)) (λ a b → A a (lookup K b)) ⟩
    det (λ a b → A a (lookup K b)) * ∏ (λ b → w (lookup K b))
      ≈⟨ *-congʳ (trans (det-cong {M = λ a b → A a (lookup K b)}
              (λ a b → reflexive (P.cong (λ t → A t (lookup K b)) (P.sym (lookup-allFin a)))))
              (sym (minor-det A (allFin d) K))) ⟩
    minor A (allFin d) K * ∏ (λ b → w (lookup K b)) ∎

------------------------------------------------------------------------
-- (2) Bézout gcds of products

_∣_ : Carrier → Carrier → Set (c ⊔ ℓ)
g ∣ x = Σ[ q ∈ Carrier ] g * q ≈ x

record BezoutGcd {n} (g : Carrier) (a : Fin n → Carrier) : Set (c ⊔ ℓ) where
  field
    divides : ∀ i → g ∣ a i
    coeff   : Fin n → Carrier
    combo   : g ≈ sum (λ i → coeff i * a i)

-- A common divisor of the family divides its Bézout gcd.
common-divisor : ∀ {n g} {a : Fin n → Carrier} → BezoutGcd g a → ∀ e → (∀ i → e ∣ a i) → e ∣ g
common-divisor {g = g} {a} G e h = q , (begin
  e * q
    ≈⟨ *-distribˡ-sum e (λ i → x i * proj₁ (h i)) ⟩
  sum (λ i → e * (x i * proj₁ (h i)))
    ≈⟨ sum-cong-≋ (λ i → trans (sym (*-assoc e (x i) _)) (trans (*-congʳ (*-comm e (x i))) (*-assoc (x i) e _))) ⟩
  sum (λ i → x i * (e * proj₁ (h i)))
    ≈⟨ sum-cong-≋ (λ i → *-congˡ (proj₂ (h i))) ⟩
  sum (λ i → x i * a i)
    ≈⟨ sym (BezoutGcd.combo G) ⟩
  g ∎)
  where
  x = BezoutGcd.coeff G
  q = sum (λ i → x i * proj₁ (h i))

record BezoutGcd₂ {p q} (g : Carrier) (a : Fin p → Fin q → Carrier) : Set (c ⊔ ℓ) where
  field
    divides : ∀ r s → g ∣ a r s
    coeff   : Fin p → Fin q → Carrier
    combo   : g ≈ sum (λ r → sum (λ s → coeff r s * a r s))

bezout-product : ∀ {p q g h} {a : Fin p → Carrier} {b : Fin q → Carrier} →
  BezoutGcd g a → BezoutGcd h b → BezoutGcd₂ (g * h) (λ r s → a r * b s)
bezout-product {g = g} {h} {a} {b} G H = record
  { divides = λ r s → let (u , eu) = BezoutGcd.divides G r ; (v , ev) = BezoutGcd.divides H s in
      u * v , trans (medial g h u v) (*-cong eu ev)
  ; coeff = λ r s → BezoutGcd.coeff G r * BezoutGcd.coeff H s
  ; combo = begin
      g * h
        ≈⟨ *-cong (BezoutGcd.combo G) (BezoutGcd.combo H) ⟩
      sum (λ r → x r * a r) * sum (λ s → y s * b s)
        ≈⟨ *-distribʳ-sum _ (λ r → x r * a r) ⟩
      sum (λ r → (x r * a r) * sum (λ s → y s * b s))
        ≈⟨ sum-cong-≋ (λ r → *-distribˡ-sum (x r * a r) (λ s → y s * b s)) ⟩
      sum (λ r → sum (λ s → (x r * a r) * (y s * b s)))
        ≈⟨ sum-cong-≋ (λ r → sum-cong-≋ (λ s → medial (x r) (a r) (y s) (b s))) ⟩
      sum (λ r → sum (λ s → (x r * y s) * (a r * b s))) ∎
  }
  where
  x = BezoutGcd.coeff G
  y = BezoutGcd.coeff H
