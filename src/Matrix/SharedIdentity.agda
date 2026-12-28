{-# OPTIONS --safe --without-K #-}
-- Shared indices across a cut, in grouped coordinates. Each side
-- records its internal assignment followed by the crossing assignment.
-- Inconsistent rows and columns are omitted by the two injections.
-- OpenAI, Arithmetic tensor geometry, Theorem 2.1, first proof step.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
module Matrix.SharedIdentity where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (_≟_; any?; remQuot-combine)
open import Data.Product.Base using (∃; _×_; _,_; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)
open import Algebra.RationalAMGM using (qsum; qsum-cong; qsum-scale; ν)
open import Matrix.FrobeniusTriangle using (Mat; frob; qsum2; qsum2-cong)
open import Matrix.MinorEnergy using (ones; frob-reindex)
open import Matrix.FrobeniusTriangle using (qsum2-scale)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing)
  using (I; delta-left; delta-right; ∑-comm; sum-combine; sum-zero)
open import Matrix.IdentityBlocks (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (I-same; I-off)

private variable a b m n r : ℕ

record Embedding (m n : ℕ) : Set where
  constructor embed
  field
    at : Fin m → Fin n
    inj : ∀ {i j} → at i ≡ at j → i ≡ j

open Embedding

-- Extend by zero. The adjoint identity transports squared norms without
-- enumerating the unused coordinates.
module _ {m n : ℕ} (e : Embedding m n) where
  extend : (Fin m → ℚ) → Fin n → ℚ
  extend f x = qsum (λ i → f i * I (at e i) x)

  extend-at : ∀ f i → extend f (at e i) ≡ f i
  extend-at f i = trans (qsum-cong (λ j → cong (f j *_) (match j))) (delta-right i f)
    where
    match : ∀ j → I (at e j) (at e i) ≡ I j i
    match j with j ≟ i
    ... | yes refl = trans (I-same (at e i)) (sym (I-same i))
    ... | no ne = trans (I-off _ _ (ne ∘ inj e)) (sym (I-off j i ne))

  extend-zero : ∀ f x → (∀ i → at e i ≡ x → Data.Empty.⊥) → extend f x ≡ 0ℚ
  extend-zero f x h = trans (qsum-cong (λ i →
    trans (cong (f i *_) (I-off _ _ (h i))) (Q.*-zeroʳ (f i)))) (sum-zero m)

  extend-dot : ∀ f g → qsum (λ x → extend f x * g x) ≡ qsum (λ i → f i * g (at e i))
  extend-dot f g = trans (qsum-cong step)
    (trans (∑-comm (λ x i → f i * (I (at e i) x * g x)))
      (qsum-cong (λ i → trans (qsum-scale (f i) (λ x → I (at e i) x * g x))
        (cong (f i *_) (delta-left (at e i) g)))))
    where
    step : ∀ x → extend f x * g x ≡ qsum (λ i → f i * (I (at e i) x * g x))
    step x = trans (Q.*-comm (extend f x) (g x)) (trans (sym (qsum-scale (g x) (λ i → f i * I (at e i) x)))
      (qsum-cong (λ i → trans (Q.*-comm (g x) (f i * I (at e i) x)) (Q.*-assoc (f i) (I (at e i) x) (g x)))))

  extend-energy : ∀ f → qsum (λ x → extend f x * extend f x) ≡ qsum (λ i → f i * f i)
  extend-energy f = trans (extend-dot f (extend f))
    (qsum-cong (λ i → cong (f i *_) (extend-at f i)))

private

  identity-energy : ∀ r → frob (I {r}) ≡ ν r
  identity-energy r = trans (qsum-cong {r} (λ i → trans (delta-left i (I i)) (I-same i))) (ones r)
  grid : ∀ a b r (F : Mat (a ℕ.* r) (b ℕ.* r)) →
    qsum2 F ≡ qsum2 {a} {b} (λ u v → qsum2 {r} {r} (λ i j → F (combine u i) (combine v j)))
  grid a b r F = trans (sum-combine a {r} (λ x → qsum (F x)))
    (qsum-cong {a} (λ u → trans
      (qsum-cong {r} (λ i → sum-combine b {r} (F (combine u i))))
      (∑-comm {r} {b} (λ i v → qsum {r} (λ j → F (combine u i) (combine v j))))))

  -- In a nonempty finite family some entry is at most the average.
  pick : ∀ {k} (f : Fin k → ℚ) (t : ℚ) → Fin k →
    qsum f ≤ qsum {k} (λ _ → t) → ∃ λ i → f i ≤ t
  pick {k} f t i₀ le with any? (λ i → f i Q.≤? t)
  ... | yes p = p
  ... | no ne = ⊥-elim (Q.≤⇒≯ le (strict f i₀ (λ i → Q.≰⇒> (λ e → ne (i , e)))))
    where
    strict : ∀ {l} (g : Fin l → ℚ) → Fin l → (∀ i → t < g i) →
      qsum {l} (λ _ → t) < qsum g
    strict {suc zero} g i h = Q.+-mono-<-≤ (h zero) Q.≤-refl
    strict {suc (suc l)} g i h = Q.+-mono-< (h zero) (strict (g ∘ suc) zero (h ∘ suc))

module Blocks {a b m n r : ℕ}
    (L : Embedding (a ℕ.* r) m) (R : Embedding (b ℕ.* r) n) where

  row : Fin a → Fin r → Fin m
  row u i = at L (combine u i)

  col : Fin b → Fin r → Fin n
  col v j = at R (combine v j)

  block : Mat m n → Fin a → Fin b → Mat r r
  block A u v i j = A (row u i) (col v j)

  -- The product of equality constraints on the crossing indices
  -- tests equality of their joint assignment.
  grouped : Mat (a ℕ.* r) (b ℕ.* r)
  grouped x y = I (proj₂ (remQuot {a} r x)) (proj₂ (remQuot {b} r y))

  shared : Mat m n
  shared x y = extend L (λ p → extend R (grouped p) y) x

  shared-block : ∀ u v i j → block shared u v i j ≡ I i j
  shared-block u v i j = trans (extend-at L (λ p → extend R (grouped p) (col v j)) (combine u i))
    (trans (extend-at R (grouped (combine u i)) (combine v j))
      (cong₂ I (cong proj₂ (remQuot-combine u i)) (cong proj₂ (remQuot-combine v j))))

  shared-energy : frob shared ≡ frob grouped
  shared-energy = trans (∑-comm (λ x y → shared x y * shared x y))
    (trans (qsum-cong (λ y → extend-energy L (λ p → extend R (grouped p) y)))
      (trans (∑-comm (λ y p → extend R (grouped p) y * extend R (grouped p) y))
        (qsum-cong (λ p → extend-energy R (grouped p)))))

  total-energy : frob shared ≡ qsum2 {a} {b} (λ _ _ → ν r)
  total-energy = trans shared-energy (trans (grid a b r (λ x y → grouped x y * grouped x y))
    (qsum2-cong {a} {b} (λ u v → trans
      (qsum2-cong {r} {r} (λ i j → cong (λ z → z * z)
        (cong₂ I (cong proj₂ (remQuot-combine u i)) (cong proj₂ (remQuot-combine v j)))))
      (identity-energy r))))

  -- Distinct internal assignments give disjoint sets of entries.
  -- Rows may repeat across different blocks, as may columns.
  blocks-energy : ∀ E → qsum2 (λ u v → frob (block E u v)) ≤ frob E
  blocks-energy E = Q.≤-trans (Q.≤-reflexive (sym (grid a b r
      (λ x y → E (at L x) (at R y) * E (at L x) (at R y)))))
    (frob-reindex (at L) (at R) (inj L) (inj R) E)

  select : ∀ E t → Fin a → Fin b → frob E ≤ t * frob shared →
    ∃ λ u → ∃ λ v → frob (block E u v) ≤ t * ν r
  select E t u₀ v₀ le = choose (pick (λ u → qsum (energy u)) (qsum target) u₀ bound)
    where
    energy : Mat a b
    energy u v = frob (block E u v)
    target : Fin b → ℚ
    target _ = t * ν r
    bound : qsum2 energy ≤ qsum2 {a} (λ _ → target)
    bound = Q.≤-trans (blocks-energy E) (Q.≤-trans le (Q.≤-reflexive
      (trans (cong (t *_) total-energy) (sym (qsum2-scale t (λ (_ : Fin a) (_ : Fin b) → ν r))))))
    choose : (∃ λ u → qsum (energy u) ≤ qsum target) →
      ∃ λ u → ∃ λ v → energy u v ≤ t * ν r
    choose (u , h) = u , pick (energy u) (t * ν r) v₀ h
