{-# OPTIONS --safe --without-K #-}
-- Odd-characteristic facts for a finite field F = F_q, q = p^r, p = 2k+1 the characteristic.
-- They are the numerical hypotheses of `LinearAlgebra.FiniteFieldQuadraticSum`:
--   * `neg-F`   : −1 ≠ 1 (since 1 + 1 ≠ 0 when the characteristic p is odd);
--   * `half-F`  : q − 1 = h + h with h > 0;
--   * `half-K`  : qⁿ = H + H + 1 with H > 0, for n ≥ 1.
-- Only `1 ≠ 0` and `p·1 = 0` are used; primality of p is not needed. `Base` states them for F alone,
-- `Facts` for F with a tower over it (its `multF` is the multiple in F).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.List.Base using (List)
open import Algebra.Properties.Semiring.Mult using () renaming (_×_ to mult)
open import Data.Product.Base using (∃; Σ; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Data.Nat.Properties as ℕP
import Data.Nat.Solver as ℕS
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)

module LinearAlgebra.FiniteFieldOddFacts where

------------------------------------------------------------------------
-- Odd natural numbers.

Odd : ℕ → Set
Odd n = Σ ℕ λ m → n ≡ suc (m + m)

odd-* : ∀ {a b} → Odd a → Odd b → Odd (a * b)
odd-* {a} {b} (x , refl) (y , refl) = (x + (y + (x * y + x * y))) , eq x y
  where
    open ℕS.+-*-Solver
    eq : ∀ x y → suc (x + x) * suc (y + y) ≡ suc ((x + (y + (x * y + x * y))) + (x + (y + (x * y + x * y))))
    eq = solve 2 (λ x y → (con 1 :+ (x :+ x)) :* (con 1 :+ (y :+ y))
                        := con 1 :+ ((x :+ (y :+ (x :* y :+ x :* y))) :+ (x :+ (y :+ (x :* y :+ x :* y))))) refl

odd-^ : ∀ {a} → Odd a → ∀ n → Odd (a ^ n)
odd-^ oa zero    = 0 , refl
odd-^ oa (suc n) = odd-* oa (odd-^ oa n)

-- q^(suc n) = H + H + 1 with q > 1 forces H > 0.
pos-half : ∀ {q₀ n H} → 0 ℕ.< q₀ → H + H + 1 ≡ suc q₀ ^ suc n → 0 ℕ.< H
pos-half {H = suc H} _ _ = ℕ.s≤s ℕ.z≤n
pos-half {q₀} {n} {zero} q₀>0 e = ⊥-elim (ℕP.<⇒≢ q₀>0 (sym (ℕP.suc-injective q≡1)))
  where
    q≡1 : suc q₀ ≡ 1
    q≡1 = ℕP.m*n≡1⇒m≡1 (suc q₀) (suc q₀ ^ n) (sym e)

------------------------------------------------------------------------

trivial : ∀ n → n ≡ 0 → (a b : Fin (suc n)) → a ≡ b
trivial .zero refl Fin.zero Fin.zero = refl

-- The facts need only the base field: `Base` takes p·1 = 0 in F.
module Base {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (p k r : ℕ) (p≡ : p ≡ suc (k + k)) (card-F : suc q₀ ≡ p ^ r)
  (char-F : mult (CommutativeRing.semiring (record { isCommutativeRing = isFieldF })) p 𝟙 ≡ 𝟘)
  where

  private
    module R = CommutativeRing (record { isCommutativeRing = isFieldF })
    multF = mult (CommutativeRing.semiring (record { isCommutativeRing = isFieldF }))

  -- If 1 + 1 = 0 then (n + n)·1 = 0.
  double-zero : 𝟙 ⊕ 𝟙 ≡ 𝟘 → ∀ n → multF (n + n) 𝟙 ≡ 𝟘
  double-zero two zero = refl
  double-zero two (suc n) =
    trans (cong (λ m → multF m 𝟙) (cong suc (ℕP.+-suc n n)))
      (trans (sym (R.+-assoc 𝟙 𝟙 (multF (n + n) 𝟙)))
        (trans (cong (_⊕ multF (n + n) 𝟙) two)
          (trans (R.+-identityˡ _) (double-zero two n))))

  -- The characteristic is odd, so 1 + 1 ≠ 0 and −1 ≠ 1.
  one-plus-one≢0 : 𝟙 ⊕ 𝟙 ≢ 𝟘
  one-plus-one≢0 two = 1≢0F (trans (sym (R.+-identityʳ 𝟙))
      (trans (cong (𝟙 ⊕_) (sym (double-zero two k))) (trans (cong (λ m → multF m 𝟙) (sym p≡)) char-F)))

  neg-F : (⊖ 𝟙) ≢ 𝟙
  neg-F ne = one-plus-one≢0 (trans (cong (𝟙 ⊕_) (sym ne)) (R.-‿inverseʳ 𝟙))

  -- q is odd: q = 2m + 1.
  odd-q : Odd (suc q₀)
  odd-q = odd-q′ (odd-^ (k , p≡) r)
    where odd-q′ : Odd (p ^ r) → Odd (suc q₀)
          odd-q′ (m , e) = m , trans card-F e

  -- q − 1 = h + h with h > 0.
  half-F : ∃ λ h → 0 ℕ.< h × h + h ≡ q₀
  half-F = half′ odd-q
    where
      half′ : Odd (suc q₀) → ∃ λ h → 0 ℕ.< h × h + h ≡ q₀
      half′ (zero  , e) = ⊥-elim (1≢0F (trivial q₀ (ℕP.suc-injective e) 𝟙 𝟘))
      half′ (suc m , e) = suc m , ℕ.s≤s ℕ.z≤n , sym (ℕP.suc-injective e)

  -- q^(suc n) = H + H + 1 with H > 0.
  half-K : ∀ n → ∃ λ H → 0 ℕ.< H × H + H + 1 ≡ suc q₀ ^ suc n
  half-K n = half″ (odd-^ odd-q (suc n))
    where
      half″ : Odd (suc q₀ ^ suc n) → ∃ λ H → 0 ℕ.< H × H + H + 1 ≡ suc q₀ ^ suc n
      half″ (H , e) = H , pos-half {q₀} {n} {H} (q₀>0 half-F) eq , eq
        where
          eq : H + H + 1 ≡ suc q₀ ^ suc n
          eq = trans (ℕP.+-comm (H + H) 1) (sym e)
          q₀>0 : (∃ λ h → 0 ℕ.< h × h + h ≡ q₀) → 0 ℕ.< q₀
          q₀>0 (h , h>0 , e′) = subst (0 ℕ.<_) e′ (ℕP.+-mono-<-≤ h>0 ℕ.z≤n)

-- The same facts stated for a tower K = F[X]/(g) over F, whose `multF` is the multiple in F.
module Facts {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p k r : ℕ) (p≡ : p ≡ suc (k + k)) (card-F : suc q₀ ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  where

  open Base isFieldF 1≢0F p k r p≡ card-F char-F public
