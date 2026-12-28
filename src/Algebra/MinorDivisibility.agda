{-# OPTIONS --safe --without-K #-}
-- Divisibility of minors of a perturbed matrix of bounded rank.
--
-- Let R be a commutative ring and q ∈ R. Let T = J·F + q·B, where J is n × r, F is r × n, B is n × n and n = r + j.
-- Then q^j divides det T (`minor-divisible`). A rank-r matrix A = J·F is perturbed by a matrix divisible by q,
-- and every minor of size r + j picks up j factors of q.
-- This is the principal-ideal case of `Algebra.MinorIdealPower.minor-in-power`, which contains the proof.
-- Source: Liouville's inequality step in `New/Model/Geodesic/Main.lean` (see `Arithmetic.MinorLiouville`); the proof here
--   is new to this library. Cauchy–Binet: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I, §2.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.MinorDivisibility {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero; _+_)
open CommutativeRing R using () renaming (_+_ to _⊕_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; lookup)
import Relation.Binary.PropositionalEquality as P
open import Algebra.SmithShape R using (_∥_; ∥-refl; ∥-cong; ∥-zero; ∥-mulʳ; ∥-mulˡ)
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Sign R using (Increasing)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)
import Algebra.MinorIdealPower R as IP

-- q^j.
pow : Carrier → ℕ → Carrier
pow q zero = 1#
pow q (suc j) = q * pow q j

private
  ∥-mul : ∀ {a b x y} → a ∥ x → b ∥ y → (a * b) ∥ (x * y)
  ∥-mul {a} {b} {x} {y} (p , e) (q , f) = p * q , trans (*-cong e f)
    (solve 4 (λ a p b q → (a :* p) :* (b :* q) := (a :* b) :* (p :* q)) refl a p b q)

  ∥-add : ∀ {d x y} → d ∥ x → d ∥ y → d ∥ (x ⊕ y)
  ∥-add {d} {x} {y} (p , e) (q , f) = p ⊕ q , trans (+-cong e f)
    (solve 3 (λ d p q → (d :* p) :+ (d :* q) := d :* (p :+ q)) refl d p q)

  ∥-ideal : ∀ d → IP.IsIdeal (d ∥_)
  ∥-ideal d = record { resp = ∥-cong ; zero∈ = ∥-zero ; add = ∥-add ; scale = λ r → ∥-mulˡ r }

  -- The ideal power of (q) consists of multiples of q^j.
  pow-∥ : ∀ q j {x} → IP.Pow (q ∥_) j x → pow q j ∥ x
  pow-∥ q zero IP.unit = _ , sym (trans (*-comm _ _) (*-identityʳ _))
  pow-∥ q (suc j) (IP.prod₁ a b) = ∥-mul a (pow-∥ q j b)
  pow-∥ q j IP.zero′ = ∥-zero
  pow-∥ q j (IP.add′ a b) = ∥-add (pow-∥ q j a) (pow-∥ q j b)
  pow-∥ q j (IP.scale′ r a) = ∥-mulˡ r (pow-∥ q j a)
  pow-∥ q j (IP.resp′ e a) = ∥-cong e (pow-∥ q j a)

-- If a divisor divides the minor on every increasing selection of rows of B, it divides det (L · B).
-- Only the increasing selections occur in the Cauchy–Binet sum.
rows : ∀ {m k} e (L : Matrix k m) (B : Matrix m k) →
  (∀ (v : Vec (Fin m) k) → Increasing 0 v → e ∥ det (λ a b → B (lookup v a) b)) → e ∥ det (L · B)
rows e = IP.rows (∥-ideal e)

-- If T = J·F + q·B with J : n × r, F : r × n, B : n × n and n = r + j, then q^j ∣ det T.
minor-divisible : ∀ q r j (J : Matrix (r + j) r) (F : Matrix r (r + j)) (B T : Matrix (r + j) (r + j)) →
  (∀ a b → T a b ≈ (J · F) a b ⊕ q * B a b) → pow q j ∥ det T
minor-divisible q r j J F B T eq = pow-∥ q j (IP.minor-in-power (q ∥_) r j J F G T (λ a b → ∥-mulʳ (B a b) ∥-refl′) eq′)
  where
  G : Matrix (r + j) (r + j)
  G a b = q * B a b
  ∥-refl′ : q ∥ q
  ∥-refl′ = ∥-refl
  eq′ : ∀ a b → T a b ≈ (J · F) a b ⊕ G a b
  eq′ = eq
