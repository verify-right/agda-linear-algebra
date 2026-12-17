{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module Addition {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as Nat using (ℕ; suc; zero; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; length; []; _∷_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ≤pred[n]; toℕ-fromℕ<)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.VandermondeInverse R using (pw; node; NV; N)
open import Tensor.Finite commutativeSemiring
open import Tensor.Decomposition commutativeSemiring
open import Tensor.Restriction commutativeSemiring
open import Matrix.Base semiring using (delta-right)

product : ∀ x i j → pw x i * pw x j ≈ pw x (i Nat.+ j)
product x zero j = *-identityˡ _
product x (suc i) j = trans (*-assoc _ _ _) (*-cong refl (product x i j))

module Interpolate (xs : List Carrier) (sep : Sep xs) (m n : ℕ)
  (fits : suc (m Nat.+ n) ≤ length xs) where
  d = length xs
  bound : ∀ (i : Fin (suc m)) (j : Fin (suc n)) → suc (toℕ i Nat.+ toℕ j) ≤ d
  bound i j = NP.≤-trans (s≤s (NP.+-mono-≤ (toℕ≤pred[n] i) (toℕ≤pred[n] j))) fits

  target : Tensor (suc m ∷ suc n ∷ d ∷ [])
  target (i , j , k , tt) = I k (fromℕ< (bound i j))

  A : ∀ {l} → Matrix l d
  A i t = pw (node xs sep t) (toℕ i)

  maps₃ : Maps (suc m ∷ suc n ∷ d ∷ []) (d ∷ d ∷ d ∷ [])
  maps₃ = A ∷ A ∷ N xs sep ∷ []

  basis : Fin d → Pure (d ∷ d ∷ d ∷ [])
  basis t = (λ i → I i t) ∷ (λ i → I i t) ∷ (λ i → I i t) ∷ []

  decomposition : Exact target d
  decomposition = exact (λ t → transform maps₃ (basis t)) proof
    where
    proof : eval (λ t → transform maps₃ (basis t)) ≈ᵗ target
    proof (i , j , k , tt) = trans (sum-cong-≋ step) (NV xs sep k (fromℕ< (bound i j)))
      where
      step : ∀ t → value (transform maps₃ (basis t)) (i , j , k , tt) ≈
        N xs sep k t * pw (node xs sep t) (toℕ (fromℕ< (bound i j)))
      step t = trans (*-cong (delta-right t (A i)) (*-cong (delta-right t (A j))
        (trans (*-identityʳ _) (delta-right t (N xs sep k)))))
        (trans (sym (*-assoc _ _ _)) (trans (*-comm _ _) (*-cong refl
          (trans (product (node xs sep t) (toℕ i) (toℕ j))
            (sym (reflexive (E.cong (pw (node xs sep t)) (toℕ-fromℕ< (bound i j)))))))))

  addition : Restricts (eval basis) target
  addition = restricts maps₃ (λ x → trans (sym (act-law maps₃ basis x)) (Exact.sound decomposition x))
