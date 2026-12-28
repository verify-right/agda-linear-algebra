{-# OPTIONS --safe --without-K #-}
-- The product formula for ℚ, in integer form.
--
-- For a prime p and a nonzero natural number n write v_p(n) for its p-adic valuation
-- (`NumberTheory.Valuation`). A list S of distinct primes covers n if every prime divisor of n is in S.
--
--   `budget-valuation`:  if S covers n ≠ 0 then ∏_{p∈S} p^{v_p(n)} = n.
--   `product-formula`:   for a nonzero rational x = a/d (a ∈ ℤ, d ≥ 1) and S covering ∣a∣ and d,
--                            ∣a∣ · ∏_{p∈S} p^{v_p(d)} = d · ∏_{p∈S} p^{v_p(∣a∣)},
--     which is |x| · ∏_{p∈S} |x|_p = 1 with |x|_p = p^{v_p(d) − v_p(a)}, multiplied out.
--
-- Proof of `budget-valuation`: each p^{v_p(n)} divides n, and the powers are coprime, so the product divides n
-- (`PrimeBudget.combine-listed`). Conversely n divides the product, by the local–global criterion
-- `Arithmetic.PrimePowerDivisibility.prime-powers⇒∣`: a prime power p^e ∣ n has e ≤ v_p(n), p ∈ S, and
-- p^{v_p(n)} divides the product.
-- Source: Bombieri–Gubler, Heights in Diophantine Geometry, Prop. 1.4.4 (product formula for ℚ);
-- grh-lean `New.log_product_formula` (New/Reduction/Lattices/Heights.lean), stated there in logarithms.
module Arithmetic.RationalProductFormula where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_; _^_; _≤_; _∸_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; ∣-antisym; m∣m*n; n∣m*n; 1∣_)
open import Data.Nat.Primality using (Prime; ¬prime[0]; ¬prime[1])
open import Data.Integer.Base using (ℤ; ∣_∣)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.PrimeBudget using (base; Primes; budget; combine-listed)
open import Arithmetic.PrimePowerDivisibility using (prime-powers⇒∣)
import NumberTheory.Valuation as V

-- v_q(n), with q standing for the prime base q = q + 2.
val : ℕ → (n : ℕ) → .{{NonZero n}} → ℕ
val q n = V.valuation q n

-- Every prime divisor of n is listed.
Covers : List ℕ → ℕ → Set
Covers qs n = ∀ q → Prime (base q) → base q ∣ n → q ∈ qs

private
  pow-∣ : ∀ p {a b} → a ≤ b → p ^ a ∣ p ^ b
  pow-∣ p {a} {b} a≤b = P.subst (p ^ a ∣_) (P.sym eq) (m∣m*n (p ^ (b ∸ a)))
    where eq : p ^ b ≡ p ^ a * p ^ (b ∸ a)
          eq = P.trans (P.cong (p ^_) (P.sym (NP.m+[n∸m]≡n a≤b))) (NP.^-distribˡ-+-* p a (b ∸ a))

  mem-∣ : ∀ {q qs} (e : ℕ → ℕ) → q ∈ qs → base q ^ e q ∣ budget e qs
  mem-∣ {q} {.q ∷ rs} e (here refl) = m∣m*n (budget e rs)
  mem-∣ {q} {r ∷ rs} e (there m) = ∣-trans (mem-∣ e m) (n∣m*n (base r ^ e r))

  -- Every prime is base q for some q.
  prime-base : ∀ p → Prime p → Σ ℕ (λ q → base q ≡ p)
  prime-base zero pp = ⊥-elim (¬prime[0] pp)
  prime-base (suc zero) pp = ⊥-elim (¬prime[1] pp)
  prime-base (suc (suc q)) pp = q , refl

-- The product of the prime powers p^{v_p(n)} over a covering list is n.
budget-valuation : ∀ n qs → .{{_ : NonZero n}} → Primes qs → Unique qs → Covers qs n →
  budget (λ q → val q n) qs ≡ n
budget-valuation n qs ps us cov = ∣-antisym below above
  where
  below : budget (λ q → val q n) qs ∣ n
  below = combine-listed (λ q → val q n) ps us (all-local qs)
    where
    all-local : ∀ xs → All (λ q → base q ^ val q n ∣ n) xs
    all-local [] = []
    all-local (q ∷ xs) = Equivalence.from (V.divides⇔ q (V.factorize q n) (val q n)) NP.≤-refl ∷ all-local xs
  above : n ∣ budget (λ q → val q n) qs
  above = prime-powers⇒∣ n _ positive local
    where
    positive : 1 ≤ n
    positive = ℕ.>-nonZero⁻¹ n
    local : ∀ p e → Prime p → p ^ e ∣ n → p ^ e ∣ budget (λ q → val q n) qs
    local p zero pp _ = 1∣ _
    local p (suc e) pp h with prime-base p pp
    ... | q , refl = ∣-trans (pow-∣ (base q) (Equivalence.to (V.divides⇔ q (V.factorize q n) (suc e)) h))
        (mem-∣ (λ r → val r n) (cov q pp (∣-trans (m∣m*n (base q ^ e)) h)))

-- |a/d| · ∏_{p∈S} |a/d|_p = 1, multiplied out: ∣a∣ · ∏ p^{v_p(d)} = d · ∏ p^{v_p(∣a∣)}.
product-formula : ∀ (a : ℤ) d qs → .{{_ : NonZero ∣ a ∣}} .{{_ : NonZero d}} → Primes qs → Unique qs →
  Covers qs ∣ a ∣ → Covers qs d →
  ∣ a ∣ * budget (λ q → val q d) qs ≡ d * budget (λ q → val q ∣ a ∣) qs
product-formula a d qs ps us ca cd =
  P.trans (P.cong (∣ a ∣ *_) (budget-valuation d qs ps us cd))
    (P.trans (NP.*-comm ∣ a ∣ d) (P.cong (d *_) (P.sym (budget-valuation ∣ a ∣ qs ps us ca))))

------------------------------------------------------------------------
-- A covering list exists

open import Data.List.Base using (map; deduplicate)
open import Data.List.Relation.Unary.All using (tabulate)
open import Data.List.Relation.Unary.All as All using ()
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-deduplicate⁺; ∈-deduplicate⁻)
open import Data.List.Relation.Unary.Unique.DecPropositional.Properties NP._≟_ using (deduplicate-!)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Primality.Factorisation using (factorise; factorisationHasAllPrimeFactors; PrimeFactorisation)
open PrimeFactorisation
open import Data.Nat.ListAction using (product)
open import Relation.Binary.PropositionalEquality using (sym)

-- Every n ≠ 0 has a list of distinct primes (as indices q) that covers it.
covering-list : ∀ n → .{{_ : NonZero n}} → Σ (List ℕ) λ T → Primes T × Unique T × Covers T n
covering-list n = T , prime-T , deduplicate-! is , cover
  where
  F = factorise n
  is = map (λ p → p ∸ 2) (factors F)
  T = deduplicate NP._≟_ is
  base-∸ : ∀ p → Prime p → base (p ∸ 2) ≡ p
  base-∸ p pp with prime-base p pp
  ... | q , refl = refl
  prime-T : Primes T
  prime-T = tabulate (λ {x} x∈T → from-map (∈-map⁻ (λ p → p ∸ 2) (∈-deduplicate⁻ NP._≟_ is x∈T)))
    where
    from-map : ∀ {x} → Σ ℕ (λ p → p ∈ factors F × x ≡ p ∸ 2) → Prime (base x)
    from-map {x} (p , p∈ , refl) = P.subst Prime (sym (base-∸ p (All.lookup (factorsPrime F) p∈))) (All.lookup (factorsPrime F) p∈)
  cover : Covers T n
  cover q pq dv = ∈-deduplicate⁺ NP._≟_ (∈-map⁺ (λ p → p ∸ 2) (factorisationHasAllPrimeFactors pq (P.subst (base q ∣_) (isFactorisation F) dv) (factorsPrime F)))
