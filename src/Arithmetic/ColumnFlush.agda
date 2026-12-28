{-# OPTIONS --safe --without-K #-}
-- Avoiding finitely many hyperplanes: the choice step of greedy column flushing.
--
-- Flushing (Chen–Yuan, arXiv:2611.28474v2, Lemma 3.4, as reported) asks for columns u₁,…,u_b such that, for every
-- block i, certain minors of the matrix (qᵢₛ(u_t)) are nonzero. When u₁,…,u_{t-1} are fixed, each such condition on
-- the next column u_t has the form ℓ(u_t) ≠ 0 for a nonzero linear functional ℓ. One needs a vector outside the
-- kernels of n such functionals. A union of n proper subspaces does not cover a vector space over a field with more
-- than n elements; this module proves that constructively and as a *search*, with no counting and no probability.
--
-- Statement (`avoid`). Let K be a field with decidable equality, V a set with a ray map `ray v s w = v + s·w`, and
-- ℓ₀,…,ℓ_{n-1} functionals that are affine along rays, `ℓ (ray v s w) = ℓ v + s·ℓ w`, each nonzero (some w has ℓ w ≠ 0).
-- Given n+1 pairwise distinct scalars, some v has ℓ_k v ≠ 0 for all k.
--
-- Proof by induction on n. Choose v avoiding ℓ₁,…,ℓ_{n-1}. If ℓ₀ v ≠ 0 we are done. Otherwise take w with ℓ₀ w ≠ 0 and
-- look at the ray v + s·w. Each ℓ_k vanishes at one value of s at most (ℓ₀ at s = 0 only), so among n+1 distinct
-- scalars one gives a vector with all ℓ_k ≠ 0 (pigeonhole, `Data.Fin.Properties.pigeonhole`).
--
-- The vector type V and the scalar type S are abstract, so the lemma serves 𝔽_p (S = K, n < |𝔽_p|) and ℚ with integral
-- vectors (S = ℤ, scalars 0,…,n) alike. "n+1 distinct scalars" is the explicit form of |F| > n. `avoid-bounded` also
-- carries an invariant Q m through the m ray steps (used for height bounds in `Arithmetic.ColumnFlushRat`).
--
-- Scope: this module proves the choice step only. The full flushing lemma additionally needs (a) the relative rank
-- factorization Mᵢ = PᵢQᵢ + Nᵢ with colspan Nᵢ ⊆ colspan[M₁ … Mᵢ₋₁] and (b) the Schur-complement functionals that
-- express "the leading t×t minor of (qᵢₛ(u_t')) stays nonzero" as ℓ(u_t) ≠ 0; neither is formalized here.
-- The statement "a union of at most |F| proper subspaces (hyperplanes) is not the whole space" is classical.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.ColumnFlush {c ℓ} (R : CommutativeRing c ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.Empty using (⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Negation using (¬_; contradiction)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Algebra.Properties.CommutativeRing R using (-‿distribˡ-*)
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning
open ≈-Reasoning
open import Algebra.Properties.Ring ring using (+-cancelˡ)

-- Cancelling a nonzero factor.
*-cancelʳ : ∀ {s s′ x} → ¬ (x ≈ 0#) → s * x ≈ s′ * x → s ≈ s′
*-cancelʳ {s} {s′} {x} nz eq with inv nz
... | y , xy = begin
  s ≈⟨ sym (*-identityʳ s) ⟩
  s * 1# ≈⟨ *-congˡ (sym xy) ⟩
  s * (x * y) ≈⟨ sym (*-assoc s x y) ⟩
  (s * x) * y ≈⟨ *-congʳ eq ⟩
  (s′ * x) * y ≈⟨ *-assoc s′ x y ⟩
  s′ * (x * y) ≈⟨ *-congˡ xy ⟩
  s′ * 1# ≈⟨ *-identityʳ s′ ⟩
  s′ ∎

-- The affine function s ↦ a + s·x has at most one zero when x ≠ 0.
root-unique : ∀ {a x s s′} → ¬ (x ≈ 0#) → a + s * x ≈ 0# → a + s′ * x ≈ 0# → s ≈ s′
root-unique {a} {x} {s} {s′} nz h h′ = *-cancelʳ nz (+-cancelˡ a _ _ (trans h (sym h′)))

-- A nonzero constant term and a vanishing value force a nonzero slope.
slope-nonzero : ∀ {a x s} → ¬ (a ≈ 0#) → a + s * x ≈ 0# → ¬ (x ≈ 0#)
slope-nonzero {a} {x} {s} na h zx = na (begin
  a ≈⟨ sym (+-identityʳ a) ⟩
  a + 0# ≈⟨ +-congˡ (sym (zeroʳ s)) ⟩
  a + s * 0# ≈⟨ +-congˡ (*-congˡ (sym zx)) ⟩
  a + s * x ≈⟨ h ⟩
  0# ∎)

-- Functionals take values in K. Vectors V move along rays `ray v s w = v + s·w` with scalars s from a set S that
-- embeds in K by ι (S = K, ι = id in the field case; S = ℤ, K = ℚ for integral vectors).
-- `Q m` is an invariant of vectors reached after m ray steps (for instance a bound on entry height); it is
-- preserved by a ray step with a scalar from σ and a vector satisfying `W`.
module _ {V S : Set} (ι : S → Carrier) (ray : V → S → V → V) where

  Affine : (V → Carrier) → Set _
  Affine f = ∀ v s w → f (ray v s w) ≈ f v + ι s * f w

  -- Nonzero functional, with a witness in the admissible set W.
  Nonzero : (V → Set) → (V → Carrier) → Set _
  Nonzero W f = Σ V λ w → W w × ¬ (f w ≈ 0#)

  -- Scalars distinct in K.
  Distinct : ∀ {m} → (Fin m → S) → Set _
  Distinct σ = ∀ i j → ι (σ i) ≈ ι (σ j) → i ≡ j

  avoid-bounded :
    (W : V → Set) (Q : ℕ → V → Set) →
    (∀ m v → Q m v → Q (suc m) v) →
    ∀ n (v₀ : V) → Q 0 v₀ → (f : Fin n → V → Carrier) → (∀ k → Affine (f k)) → (∀ k → Nonzero W (f k)) →
    (σ : Fin (suc n) → S) → Distinct σ → (∀ m v i w → Q m v → W w → Q (suc m) (ray v (σ i) w)) →
    Σ V λ v → Q n v × ∀ k → ¬ (f k v ≈ 0#)
  avoid-bounded W Q mono zero v₀ q₀ f aff nz σ d Qray = v₀ , q₀ , λ ()
  avoid-bounded W Q mono (suc n) v₀ q₀ f aff nz σ d Qray
    with avoid-bounded W Q mono n v₀ q₀ (λ k → f (suc k)) (λ k → aff (suc k)) (λ k → nz (suc k))
           (λ i → σ (suc i)) (λ i j e → Fin.suc-injective (d (suc i) (suc j) e)) (λ m v i w → Qray m v (suc i) w)
  ... | v , qv , good = step (f zero v ≟ 0#)
    where
      step : Dec (f zero v ≈ 0#) → Σ V λ v′ → Q (suc n) v′ × ∀ k → ¬ (f k v′ ≈ 0#)
      step (no nzv) = v , mono n v qv , λ { zero → nzv ; (suc k) → good k }
      step (yes _) = ray-choice (nz zero)
        where
          ray-choice : Nonzero W (f zero) → Σ V λ v′ → Q (suc n) v′ × ∀ k → ¬ (f k v′ ≈ 0#)
          ray-choice (w , ww , nw) = finish (Fin.¬∀⇒∃¬ (suc (suc n)) P P? no-all)
            where
              Bad : Fin (suc n) → S → Set _
              Bad k s = f k (ray v s w) ≈ 0#

              P : Fin (suc (suc n)) → Set _
              P i = ∃ λ k → Bad k (σ i)

              P? : ∀ i → Dec (P i)
              P? i = Fin.any? (λ k → f k (ray v (σ i) w) ≟ 0#)

              affine-zero : ∀ k s → Bad k s → f k v + ι s * f k w ≈ 0#
              affine-zero k s b = trans (sym (aff k v s w)) b

              slope : ∀ k s → Bad k s → ¬ (f k w ≈ 0#)
              slope zero s b = nw
              slope (suc k) s b = slope-nonzero (good k) (affine-zero (suc k) s b)

              unique : ∀ k {s s′} → Bad k s → Bad k s′ → ι s ≈ ι s′
              unique k {s} b b′ = root-unique (slope k s b) (affine-zero k s b) (affine-zero k _ b′)

              no-all : ¬ (∀ i → P i)
              no-all all with Fin.pigeonhole (s≤s ≤-refl) (λ i → proj₁ (all i))
              ... | i , j , i<j , eq with all i | all j
              ... | k , b | k′ , b′ rewrite eq =
                    Fin.<-irrefl (d i j (unique k′ b b′)) i<j

              finish : ∃ (λ i → ¬ P i) → Σ V λ v′ → Q (suc n) v′ × ∀ k → ¬ (f k v′ ≈ 0#)
              finish (i , np) = ray v (σ i) w , Qray n v i w qv ww , λ k b → np (k , b)

  -- Without invariants: n affine nonzero functionals and n+1 distinct scalars leave a common non-root.
  avoid : ∀ n (v₀ : V) (f : Fin n → V → Carrier) → (∀ k → Affine (f k)) →
          (∀ k → Nonzero (λ _ → ⊤) (f k)) → (σ : Fin (suc n) → S) → Distinct σ →
          Σ V λ v → ∀ k → ¬ (f k v ≈ 0#)
  avoid n v₀ f aff nz σ d with avoid-bounded (λ _ → ⊤) (λ _ _ → ⊤) (λ _ _ _ → tt) n v₀ tt f aff nz σ d (λ _ _ _ _ _ _ → tt)
  ... | v , _ , good = v , good
