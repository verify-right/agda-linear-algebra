{-# OPTIONS --safe --without-K #-}
-- Every admissible prime of ℤ[√d] is split, inert or ramified, with its `PrimeData`.
--
-- Let p = base q be a prime. `Admissible d q` holds if
--   * p ramifies: d = u·p with p ∤ u (this includes p = 2 | d); or
--   * p is odd and p ∤ d.
-- In the second case, d is a square modulo p or it is not; this is decided by a search over the residues 0, …, p−1
-- (`classify`). If r² ≡ d (mod p), then p ∤ 2r, so `Arithmetic.QuadraticHensel.hensel-root` gives a p-adic square root
-- of d: p is split. Otherwise every x satisfies p ∤ x² − d, because x² − d ≡ (x mod p)² − d: p is inert.
--   `prime-data`:  an admissible prime has `PrimeData` for every a with nonzero norm.
--   `norm-product-admissible`: |N a| = ∏_{p∈S} ∏_{𝔭∣p} N𝔭^{v_𝔭(a)} for a covering list S of admissible primes.
-- The prime 2 with d odd is not covered (the maximal order of ℚ(√d) is larger than ℤ[√d] when d ≡ 1 mod 4, and 2
-- is not invertible mod 2). It is admissible only if 2 ∣ N a is excluded, i.e. 2 ∉ S.
-- Reference: Neukirch, Algebraic Number Theory, Ch. I, Prop. 8.3.
module Arithmetic.QuadraticClassification where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility as ND using ()
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_) renaming (∣_∣ to ∣_∣ᶻ)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_%ℕ_; _/ℕ_; a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (_∣_; _∣?_; divides; ∣m∣n⇒∣m-n; ∣m⇒∣-m; ∣⇒∣ᵤ; ∣ᵤ⇒∣)
open import Data.Product.Base using (_×_; _,_; Σ; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Negation using ()
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Data.Nat.Primality using (Prime; euclidsLemma; prime⇒irreducible)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; norm; Regular)
open import Arithmetic.QuadraticSplitPrime using (Root)
open import Arithmetic.QuadraticHensel using (hensel-root)
open import Arithmetic.QuadraticNormProduct
open PrimeData
open import Integer.Bezout using (bezout; bezout-of)
open import Data.Integer.Divisibility.Signed using (∣m⇒∣m*n)

module _ {d : ℤ} {q : ℕ} (pp : Prime (base q)) where

  private
    P₀ : ℤ
    P₀ = + base q

  prime-mul : ∀ a b → P₀ ∣ a * b → P₀ ∣ a ⊎ P₀ ∣ b
  prime-mul a b h with euclidsLemma ∣ a ∣ᶻ ∣ b ∣ᶻ pp (P.subst (base q ND.∣_) (ZP.∣i*j∣≡∣i∣*∣j∣ a b) (∣⇒∣ᵤ h))
  ... | inj₁ y = inj₁ (∣ᵤ⇒∣ y)
  ... | inj₂ y = inj₂ (∣ᵤ⇒∣ y)

  -- An inverse of y modulo p.
  inverse : ∀ y → ¬ (P₀ ∣ y) → Σ ℤ (λ t → P₀ ∣ t * y - + 1)
  inverse y np with bezout-of P₀ y
  ... | bezout g a′ b′ s t a≡ b≡ u
    with prime⇒irreducible pp {g} (ND.divides ∣ a′ ∣ᶻ (P.trans (P.cong ∣_∣ᶻ a≡)
           (P.trans (ZP.∣i*j∣≡∣i∣*∣j∣ (+ g) a′) (NP.*-comm g ∣ a′ ∣ᶻ))))
  ...   | inj₁ refl = t , divides (- s) (P.trans (P.cong (λ z → t * z - + 1) b≡′)
            (P.trans (go s t a′ b′ u) (P.cong (λ z → (- s) * z) (P.sym a≡′))))
    where
    a≡′ : P₀ ≡ a′
    a≡′ = P.trans a≡ (ZP.*-identityˡ a′)
    b≡′ : y ≡ b′
    b≡′ = P.trans b≡ (ZP.*-identityˡ b′)
    go : ∀ s t A B → s * A + t * B ≡ + 1 → t * B - + 1 ≡ (- s) * A
    go s t A B u = P.trans (P.cong (λ z → t * B - z) (P.sym u)) (alg s t A B)
      where alg : ∀ s t A B → t * B - (s * A + t * B) ≡ (- s) * A
            alg = solve-∀
  ...   | inj₂ refl = ⊥-elim (np (divides b′ (P.trans b≡ (ZP.*-comm P₀ b′))))

  -- Odd p ∤ d: d is a square mod p (a p-adic square root) or a non-residue.
  classify : base q ≢ 2 → ¬ (P₀ ∣ d) → Root d q ⊎ (∀ x → ¬ (P₀ ∣ x * x - d))
  classify odd nd with FP.any? {n = base q} (λ r → P₀ ∣? (+ toℕ r * + toℕ r - d))
  ... | yes (r , h) = inj₁ (hensel-root d q (+ toℕ r) t h ht)
    where
    nr : ¬ (P₀ ∣ + toℕ r)
    nr hr = nd (P.subst (P₀ ∣_) (cancel (+ toℕ r * + toℕ r) d)
      (∣m∣n⇒∣m-n (∣m⇒∣m*n (+ toℕ r) hr) h))
      where cancel : ∀ A B → A - (A - B) ≡ B
            cancel = solve-∀
    n2 : ¬ (P₀ ∣ + 2)
    n2 h2 = odd (NP.≤-antisym (ND.∣⇒≤ (∣⇒∣ᵤ h2)) (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)))
    n2r : ¬ (P₀ ∣ + 2 * + toℕ r)
    n2r h2r with prime-mul (+ 2) (+ toℕ r) h2r
    ... | inj₁ x = n2 x
    ... | inj₂ x = nr x
    inv2r : Σ ℤ (λ t → P₀ ∣ t * (+ 2 * + toℕ r) - + 1)
    inv2r = inverse (+ 2 * + toℕ r) n2r
    t : ℤ
    t = Σ.proj₁ inv2r
    ht : P₀ ∣ + 1 - + 2 * + toℕ r * t
    ht = P.subst (P₀ ∣_) (alg t (+ toℕ r)) (∣m⇒∣-m (Σ.proj₂ inv2r))
      where alg : ∀ t r → - (t * (+ 2 * r) - + 1) ≡ + 1 - + 2 * r * t
            alg = solve-∀
  ... | no none = inj₂ (nonres (λ r h → none (r , h)))
    where
    rlt : ∀ x → (x %ℕ base q) ℕ.< base q
    rlt x = n%ℕd<d x (base q)
    cong-toℕ : ∀ x → + toℕ (fromℕ< (rlt x)) ≡ + (x %ℕ base q)
    cong-toℕ x = P.cong +_ (FP.toℕ-fromℕ< (rlt x))
    key : ∀ r k P d → (r + k * P) * (r + k * P) - d - ((+ 2 * r * k + k * k * P) * P) ≡ r * r - d
    key = solve-∀
    red : ∀ x → P₀ ∣ x * x - d → P₀ ∣ + (x %ℕ base q) * + (x %ℕ base q) - d
    red x hx = P.subst (P₀ ∣_) (key (+ (x %ℕ base q)) (x /ℕ base q) P₀ d)
      (∣m∣n⇒∣m-n hx′ (divides (+ 2 * + (x %ℕ base q) * (x /ℕ base q) + (x /ℕ base q) * (x /ℕ base q) * P₀) refl))
      where
      hx′ : P₀ ∣ (+ (x %ℕ base q) + (x /ℕ base q) * P₀) * (+ (x %ℕ base q) + (x /ℕ base q) * P₀) - d
      hx′ = P.subst (λ z → P₀ ∣ z * z - d) (a≡a%ℕn+[a/ℕn]*n x (base q)) hx
    nonres : (∀ (r : Fin (base q)) → ¬ (P₀ ∣ + toℕ r * + toℕ r - d)) → ∀ x → ¬ (P₀ ∣ x * x - d)
    nonres none′ x hx = none′ (fromℕ< (rlt x))
      (P.subst (λ z → P₀ ∣ z * z - d) (P.sym (cong-toℕ x)) (red x hx))

Admissible : ℤ → ℕ → Set
Admissible d q = (Σ ℤ λ u → d ≡ u * + base q × ¬ (+ base q ∣ u)) ⊎ (base q ≢ 2 × ¬ (+ base q ∣ d))

prime-data : ∀ {d q} → Prime (base q) → Admissible d q → ∀ (a : Z[√ d ]) (r : Regular a) → PrimeData d q a r
prime-data {q = q} pp (inj₁ _) a r = ramified-data q a r
prime-data pp (inj₂ (odd , nd)) a r with classify pp odd nd
... | inj₁ R = split-data pp R a r
... | inj₂ nr = inert-data pp nr a r

------------------------------------------------------------------------
-- The global identity for a covering list of admissible primes

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.RationalProductFormula using (Covers)
open import Arithmetic.QuadraticIntegerNorm using (norm-product; w)
open import Data.Nat.Base as N using (_^_)

module _ {d : ℤ} (a : Z[√ d ]) (r : Regular a) where

  -- ∏_{𝔭∣p, p∈S} N𝔭^{v_𝔭(a)} over a list S of admissible primes.
  prod-adm : ∀ qs → Primes qs → All (Admissible d) qs → ℕ
  prod-adm [] [] [] = 1
  prod-adm (q ∷ qs) (pq ∷ ps) (ad ∷ as) = ideal-product (base q) (ideals (prime-data pq ad a r)) N.* prod-adm qs ps as

  prod-adm-budget : ∀ qs ps as → prod-adm qs ps as P.≡ budget (λ q → w q a r) qs
  prod-adm-budget [] [] [] = refl
  prod-adm-budget (q ∷ qs) (pq ∷ ps) (ad ∷ as) = P.cong₂ N._*_
    (P.trans (ideal-product-pow (base q) (ideals (prime-data pq ad a r)))
             (P.cong (base q ^_) (sum-eq (prime-data pq ad a r))))
    (prod-adm-budget qs ps as)

  -- |N a| = ∏_{p∈S} ∏_{𝔭∣p} N𝔭^{v_𝔭(a)}, with no `PrimeData` hypothesis.
  norm-product-admissible : ∀ qs (ps : Primes qs) (as : All (Admissible d) qs) → Unique qs →
    Covers qs ∣ norm a ∣ᶻ → prod-adm qs ps as P.≡ ∣ norm a ∣ᶻ
  norm-product-admissible qs ps as us cov = P.trans (prod-adm-budget qs ps as) (norm-product a r qs ps us cov)
