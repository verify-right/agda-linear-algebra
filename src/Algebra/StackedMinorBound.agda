{-# OPTIONS --safe --without-K #-}
-- Minors of a matrix with scaled rows are divisible by a power of π.
--
-- Let U be a uniformizer and M an N × n matrix with rows Mᵣ = sᵣ·Cᵣ. Suppose
-- π^{ê r} ∣ sᵣ, where ê = (k zeros, then e₀, e₁, …) and e is nondecreasing. Then
-- π^E divides every n × n minor of M, E = ê₀ + … + ê_{n−1} (`scaled-minor-divides`).
-- Proof. A minor with a repeated row is 0 (`all-selections`). Otherwise its rows are
-- distinct (f : Fin n → Fin N injective); the scalars sᵣ factor out of the rows
-- (`Matrix.Determinant.det-row-scale`), and distinct values of a nondecreasing sequence
-- sum to at least its first n terms (`Fin.InjectiveSum.initial-sum-≤`).
-- Instance `minor-divides`: M = [G ; diag d] with k rows in G, s = (1,…,1,d₀,…,d_{n−1}).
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
open import Function.Base using (_∘_)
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
open import Matrix.Base semiring using (I)
open import Matrix.Determinant R using (det; D; ∏; Row; det-cong; det-row-scale)
open import Matrix.Adjugate R using (repeated-rows)
open import Algebra.SmithDivisors R using (Divides)
open import Algebra.UniformizerValuation R using (Uniformizer; πpow; πpow-+; Dvd)
open import Fin.InjectiveSum using (Σ; initial-sum-≤)
open import Fin.ExponentSums using (shift; shift-lt; shift-ge; shift-mono)
open import Data.Vec.Base using (map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate)

-- A divisor of every minor with distinct rows divides every minor.
module _ {N n : ℕ} (M : Matrix N n) {X : Carrier}
  (h : ∀ (f : Fin n → Fin N) (j : Fin n → Fin n) → (∀ u v → f u P.≡ f v → u P.≡ v) →
       Dvd X (det (λ u v → M (f u) (j v)))) where

  -- A minor with a repeated row vanishes.
  repeated-zero : (f : Fin n → Fin N) (j : Fin n → Fin n) (u v : Fin n) → u Fin.< v → f u P.≡ f v →
    det (λ r s → M (f r) (j s)) ≈ 0#
  repeated-zero f j u v lt eq = trans (reflexive (P.cong D (tabulate-∘ rowsA f)))
    (repeated-rows rowsA (tabulate f) lt
      (P.trans (lookup∘tabulate f u) (P.trans eq (P.sym (lookup∘tabulate f v)))))
    where
    rowsA : Fin N → Row n
    rowsA r s = M r (j s)

  all-selections : (f : Fin n → Fin N) (j : Fin n → Fin n) → Dvd X (det (λ u v → M (f u) (j v)))
  all-selections f j with FP.all? (λ u → FP.all? (λ v → (f u FP.≟ f v) →-dec (u FP.≟ v)))
  ... | yes inj = h f j (λ u v → inj u v)
  ... | no ¬inj with FP.¬∀⟶∃¬ n _ (λ u → FP.all? (λ v → (f u FP.≟ f v) →-dec (u FP.≟ v))) ¬inj
  ...   | u , ¬u with FP.¬∀⟶∃¬ n _ (λ v → (f u FP.≟ f v) →-dec (u FP.≟ v)) ¬u
  ...     | v , ¬v with f u FP.≟ f v
  ...       | no ne = ⊥-elim (¬v (λ eq → ⊥-elim (ne eq)))
  ...       | yes eq with FP.<-cmp u v
  ...         | Relation.Binary.tri< lt _ _ = 0# , trans (repeated-zero f j u v lt eq) (sym (zeroʳ _))
  ...         | Relation.Binary.tri≈ _ ueq _ = ⊥-elim (¬v (λ _ → ueq))
  ...         | Relation.Binary.tri> _ _ gt = 0# , trans (repeated-zero f j v u gt (P.sym eq)) (sym (zeroʳ _))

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

  -- Rows scaled by sₓ with π^{ê x} ∣ sₓ, where ê = e preceded by k zeros and e nondecreasing:
  -- every n × n minor is divisible by π^{ê 0 + … + ê (n−1)}.
  module _ {N n : ℕ} (k : ℕ) (M C : Matrix N n) (s : Fin N → Carrier)
    (hM : ∀ r v → M r v ≈ s r * C r v) (e : ℕ → ℕ)
    (mono : ∀ a b → a ≤ b → e a ≤ e b) (hs : ∀ x → Dvd (pw (shift e k (toℕ x))) (s x)) where

    scaled-minor-divides : (f : Fin n → Fin N) (j : Fin n → Fin n) →
      Dvd (pw (Σ n (λ t → shift e k (toℕ t)))) (det (λ u v → M (f u) (j v)))
    scaled-minor-divides = all-selections M inj-case
      where
      inj-case : ∀ f j → (∀ u v → f u P.≡ f v → u P.≡ v) →
        Dvd (pw (Σ n (λ t → shift e k (toℕ t)))) (det (λ u v → M (f u) (j v)))
      inj-case f j inj = Dvd-trans (pow-≤ low) (Dvd-trans prod
        (_ , trans (det-cong (λ u v → hM (f u) (j v))) (det-row-scale (λ u → s (f u)) (λ u v → C (f u) (j v)))))
        where
        low = initial-sum-≤ N n (shift e k) (shift-mono e mono k) f inj
        prod : Dvd (pw (Σ n (λ u → shift e k (toℕ (f u))))) (∏ (λ u → s (f u)))
        prod = pow-∏ n _ _ (λ u → hs (f u))

  module _ {n k : ℕ} (d : Fin n → Carrier) (G : Matrix k n) (e : ℕ → ℕ)
    (mono : ∀ a b → a ≤ b → e a ≤ e b) (hd : ∀ a → Dvd (pw (e (toℕ a))) (d a)) where

    -- Row x of [G ; D] contributes π^{ê x}.
    row-pow : ∀ x → Dvd (pw (shift e k (toℕ x))) ([ (λ _ → 1#) , d ] (splitAt k x))
    row-pow = fin-cases k n _ left right
      where
      left : ∀ b → Dvd (pw (shift e k (toℕ (b ↑ˡ n)))) ([ (λ _ → 1#) , d ] (splitAt k (b ↑ˡ n)))
      left b rewrite FP.splitAt-↑ˡ k b n | FP.toℕ-↑ˡ b n | shift-lt e k (toℕ b) (FP.toℕ<n b) = 1# , sym (*-identityʳ 1#)
      right : ∀ a → Dvd (pw (shift e k (toℕ (k ↑ʳ a)))) ([ (λ _ → 1#) , d ] (splitAt k (k ↑ʳ a)))
      right a rewrite FP.splitAt-↑ʳ k n a | FP.toℕ-↑ʳ k a | shift-ge e k (toℕ a) = hd a

    -- Every n × n minor of [G ; diag d] is divisible by π^E.
    minor-divides : (f : Fin n → Fin (k +ℕ n)) (j : Fin n → Fin n) →
      Dvd (pw (Σ n (λ t → shift e k (toℕ t)))) (det (λ u v → vcat G (diag d) (f u) (j v)))
    minor-divides = scaled-minor-divides k (vcat G (diag d)) C ([ (λ _ → 1#) , d ] ∘ splitAt k) entry e mono row-pow
      where
      C : Matrix (k +ℕ n) n
      C r v = [ (λ b → G b v) , (λ a → I a v) ] (splitAt k r)
      go : ∀ w v → [ (λ b → G b v) , (λ a → diag d a v) ] w ≈ [ (λ _ → 1#) , d ] w * [ (λ b → G b v) , (λ a → I a v) ] w
      go (inj₁ b) v = sym (*-identityˡ _)
      go (inj₂ a) v = *-comm _ _
      entry : ∀ r v → vcat G (diag d) r v ≈ ([ (λ _ → 1#) , d ] ∘ splitAt k) r * C r v
      entry r v = go (splitAt k r) v
