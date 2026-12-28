{-# OPTIONS --safe --without-K #-}
-- Rank defects of indexed Kronecker products ⨂ᵢ Aᵢ over Fin k.
--
--   ⨂ A       = A 0 ⊗ (A 1 ⊗ (… ⊗ [1]))      (shapes ∏ mᵢ × ∏ nᵢ)
--   budget    = r 0 · ∏_{i>0} nᵢ + n 0 · budget (tail)
--   defect-⨂  (∀ i. Defect (r i) (A i) (A′ i)) → Defect (budget r) (⨂ A) (⨂ A′)
--
-- By induction on k from `Matrix.RankDefect.Kronecker.defect-⊗`; the base case
-- is `defect-refl` for the 1 × 1 identity.  For k = 2 the budget is r₀ n₁ + n₀ r₁.
open import Algebra.Bundles using (CommutativeRing)

module Matrix.RankDefect.PiKronecker {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (commutativeSemiring)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; I)
open import Matrix.Kronecker commutativeSemiring using (_⊗_)
open import Matrix.RankDefect.Core R
open import Matrix.RankDefect.Kronecker R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin

prodℕ : ∀ k → (Fin k → ℕ) → ℕ
prodℕ zero m = 1
prodℕ (suc k) m = m Fin.zero ℕ.* prodℕ k (λ i → m (Fin.suc i))

⨂ : ∀ k {m n : Fin k → ℕ} → (∀ i → Matrix (m i) (n i)) → Matrix (prodℕ k m) (prodℕ k n)
⨂ zero A = I {1}
⨂ (suc k) A = A Fin.zero ⊗ ⨂ k (λ i → A (Fin.suc i))

budget : ∀ k → (n r : Fin k → ℕ) → ℕ
budget zero n r = 0
budget (suc k) n r = r Fin.zero ℕ.* prodℕ k (λ i → n (Fin.suc i)) ℕ.+ n Fin.zero ℕ.* budget k (λ i → n (Fin.suc i)) (λ i → r (Fin.suc i))

defect-⨂ : ∀ k {m n r : Fin k → ℕ} {A A′ : ∀ i → Matrix (m i) (n i)}
         → (∀ i → Defect (r i) (A i) (A′ i)) → Defect (budget k n r) (⨂ k A) (⨂ k A′)
defect-⨂ zero d = defect-refl (I {1})
defect-⨂ (suc k) d = defect-⊗ (d Fin.zero) (defect-⨂ k (λ i → d (Fin.suc i)))
