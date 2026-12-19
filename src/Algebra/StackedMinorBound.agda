{-# OPTIONS --safe --without-K #-}
-- Every n × n minor of [G ; diag d] is divisible by a power of π.
--
-- Let U be a uniformizer, D = diag d (n × n) and G a k × n matrix. Suppose
-- π^{e a} ∣ d_a for a nondecreasing e : ℕ → ℕ. Then π^E divides every n × n
-- minor of the stacked matrix [G ; D], where
--   E = e₀ + e₁ + … + e_{n−k−1}           (the n − k smallest exponents).
-- Proof. A minor with a repeated row is 0. Otherwise its rows are distinct
-- (injective f : Fin n → Fin (k+n)), and by `minor-factor-top` it is divisible by
-- the product of d_a over the rows of D used. Give the k rows of G exponent 0 and
-- row a of D exponent e a; this sequence ê is nondecreasing, and distinct values
-- sum to at least the first n terms (`Fin.InjectiveSum.initial-sum-≤`). The first
-- n terms of ê are 0,…,0,e₀,…,e_{n−k−1}.
-- This is the divisibility half of the bound "length of a k-generated submodule
-- ≤ sum of the k largest exponents" (Lang, Algebra, rev. 3rd ed., Ch. XIII, §4).
open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup
module Algebra.StackedMinorBound {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; splitAt; toℕ; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Decidable using (_→-dec_)
import Relation.Binary.PropositionalEquality as P
import Relation.Binary
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix)
open import Matrix.BlockCat semiring using (vcat; fin-cases)
open import Matrix.QuotientDiagonal R using (diag)
open import Matrix.Determinant R using (det; D; ∏; Row)
open import Matrix.Adjugate R using (repeated-rows)
open import Algebra.StackedMinorDivisor R using (scaleᵗ; minor-factor-top)
open import Algebra.SmithDivisors R using (Divides)
open import Algebra.UniformizerValuation R using (Uniformizer; πpow; πpow-+; Dvd)
open import Fin.InjectiveSum using (Σ; initial-sum-≤)
open import Data.Vec.Base using (map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate)

-- ê: the exponent sequence with k zeros placed first.
shift : (ℕ → ℕ) → ℕ → ℕ → ℕ
shift e zero j = e j
shift e (suc k) zero = 0
shift e (suc k) (suc j) = shift e k j

shift-lt : ∀ e k j → j ℕ.< k → shift e k j P.≡ 0
shift-lt e (suc k) zero lt = P.refl
shift-lt e (suc k) (suc j) (s≤s lt) = shift-lt e k j lt

shift-ge : ∀ e k a → shift e k (k +ℕ a) P.≡ e a
shift-ge e zero a = P.refl
shift-ge e (suc k) a = shift-ge e k a

shift-mono : ∀ e → (∀ a b → a ≤ b → e a ≤ e b) → ∀ k a b → a ≤ b → shift e k a ≤ shift e k b
shift-mono e m zero a b le = m a b le
shift-mono e m (suc k) zero b le = z≤n
shift-mono e m (suc k) (suc a) (suc b) (s≤s le) = shift-mono e m k a b le

module _ (U : Uniformizer) where
  private
    pw = πpow U
    module CS = Algebra.Properties.CommutativeSemigroup (CommutativeMonoid.commutativeSemigroup *-commutativeMonoid)

  Dvd-trans : ∀ {a b x} → Dvd a b → Dvd b x → Dvd a x
  Dvd-trans (p , e) (q , f) = p * q , trans f (trans (*-congʳ e) (*-assoc _ _ _))

  -- π^s ∣ ∏ x when π^{sᵤ} ∣ xᵤ.
  pow-∏ : ∀ n (s : Fin n → ℕ) (x : Fin n → Carrier) → (∀ u → Dvd (pw (s u)) (x u)) → Dvd (pw (Σ n s)) (∏ x)
  pow-∏ zero s x h = 1# , sym (*-identityʳ 1#)
  pow-∏ (suc n) s x h with h Fin.zero | pow-∏ n (λ j → s (Fin.suc j)) (λ j → x (Fin.suc j)) (λ j → h (Fin.suc j))
  ... | (a , ea) | (b , eb) = a * b , (begin
    x Fin.zero * ∏ (λ j → x (Fin.suc j))
      ≈⟨ *-cong ea eb ⟩
    (pw (s Fin.zero) * a) * (pw (Σ n (λ j → s (Fin.suc j))) * b)
      ≈⟨ CS.medial _ _ _ _ ⟩
    (pw (s Fin.zero) * pw (Σ n (λ j → s (Fin.suc j)))) * (a * b)
      ≈⟨ *-congʳ (sym (πpow-+ U (s Fin.zero) _)) ⟩
    pw (s Fin.zero +ℕ Σ n (λ j → s (Fin.suc j))) * (a * b) ∎)

  -- π^s ∣ π^t when s ≤ t.
  pow-≤ : ∀ {s t} → s ≤ t → Dvd (pw s) (pw t)
  pow-≤ {s} {t} le with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , P.refl = pw o , πpow-+ U s o

  module _ {n k : ℕ} (d : Fin n → Carrier) (G : Matrix k n) (e : ℕ → ℕ)
    (mono : ∀ a b → a ≤ b → e a ≤ e b) (hd : ∀ a → Dvd (pw (e (toℕ a))) (d a)) where

    private
      M : Matrix (k +ℕ n) n
      M = vcat G (diag d)

    -- Row x of [G ; D] contributes π^{ê x}.
    row-pow : ∀ x → Dvd (pw (shift e k (toℕ x))) ([ (λ _ → 1#) , d ] (splitAt k x))
    row-pow = fin-cases k n _ left right
      where
      left : ∀ b → Dvd (pw (shift e k (toℕ (b ↑ˡ n)))) ([ (λ _ → 1#) , d ] (splitAt k (b ↑ˡ n)))
      left b rewrite FP.splitAt-↑ˡ k b n | FP.toℕ-↑ˡ b n | shift-lt e k (toℕ b) (FP.toℕ<n b) = 1# , sym (*-identityʳ 1#)
      right : ∀ a → Dvd (pw (shift e k (toℕ (k ↑ʳ a)))) ([ (λ _ → 1#) , d ] (splitAt k (k ↑ʳ a)))
      right a rewrite FP.splitAt-↑ʳ k n a | FP.toℕ-↑ʳ k a | shift-ge e k (toℕ a) = hd a

    minor-bound : (f : Fin n → Fin (k +ℕ n)) (j : Fin n → Fin n) →
      (∀ u v → f u P.≡ f v → u P.≡ v) →
      Dvd (pw (Σ n (λ t → shift e k (toℕ t)))) (det (λ u v → M (f u) (j v)))
    minor-bound f j inj = Dvd-trans (pow-≤ low) (Dvd-trans prod (_ , minor-factor-top d G f j))
      where
      low = initial-sum-≤ (k +ℕ n) n (shift e k) (shift-mono e mono k) f inj
      prod : Dvd (pw (Σ n (λ u → shift e k (toℕ (f u))))) (∏ (scaleᵗ d f))
      prod = pow-∏ n _ _ (λ u → row-pow (f u))

    -- A minor with a repeated row vanishes.
    repeated-zero : (f : Fin n → Fin (k +ℕ n)) (j : Fin n → Fin n) (u v : Fin n) → u Fin.< v → f u P.≡ f v →
      det (λ r s → M (f r) (j s)) ≈ 0#
    repeated-zero f j u v lt eq = trans (reflexive (P.cong D (tabulate-∘ rowsA f)))
      (repeated-rows rowsA (tabulate f) lt
        (P.trans (lookup∘tabulate f u) (P.trans eq (P.sym (lookup∘tabulate f v)))))
      where
      rowsA : Fin (k +ℕ n) → Row n
      rowsA r s = M r (j s)

    -- Every n × n minor of [G ; diag d] is divisible by π^E.
    minor-divides : (f : Fin n → Fin (k +ℕ n)) (j : Fin n → Fin n) →
      Dvd (pw (Σ n (λ t → shift e k (toℕ t)))) (det (λ u v → M (f u) (j v)))
    minor-divides f j with FP.all? (λ u → FP.all? (λ v → (f u FP.≟ f v) →-dec (u FP.≟ v)))
    ... | yes inj = minor-bound f j (λ u v → inj u v)
    ... | no ¬inj with FP.¬∀⟶∃¬ n _ (λ u → FP.all? (λ v → (f u FP.≟ f v) →-dec (u FP.≟ v))) ¬inj
    ...   | u , ¬u with FP.¬∀⟶∃¬ n _ (λ v → (f u FP.≟ f v) →-dec (u FP.≟ v)) ¬u
    ...     | v , ¬v with f u FP.≟ f v
    ...       | no ne = ⊥-elim (¬v (λ eq → ⊥-elim (ne eq)))
    ...       | yes eq with FP.<-cmp u v
    ...         | Relation.Binary.tri< lt _ _ = 0# , trans (repeated-zero f j u v lt eq) (sym (zeroʳ _))
    ...         | Relation.Binary.tri≈ _ ueq _ = ⊥-elim (¬v (λ _ → ueq))
    ...         | Relation.Binary.tri> _ _ gt = 0# , trans (repeated-zero f j v u gt (P.sym eq)) (sym (zeroʳ _))
