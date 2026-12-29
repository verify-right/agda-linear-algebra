{-# OPTIONS --safe --without-K #-}
-- Paper 25, Proposition 3.3 (ATG review N13), part 1: no relation of S = (x, the 15 binary vectors) with
-- at most 4 nonzero entries involves x:  `x-free : S c = 0 → nnz c ≤ 4 → c x = 0`.
--
-- Argument of the paper.  If c_x ≠ 0 and c has at most 3 further nonzero entries b₁,b₂,b₃, the three binary
-- vectors satisfy a common binary linear form φ ≠ 0 (checked for all 15³ triples: `orth-all`).  Applying φ to
-- Σ cᵢ Sᵢ = 0 leaves c_x φ(x) = 0, and φ(x) ≠ 0 for every nonzero binary φ because 1, α, α², α³ are
-- 𝔽₂-independent (checked for the 15 forms: `x-nonzero`).
module LinearAlgebra.CircuitQuotientBinary where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-pred)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (toWitness; _×?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Algebra.F16
open import LinearAlgebra.CircuitQuotientExample using (B; S)
open import LinearAlgebra.Elimination isField₁₆ _≟_ inverse₁₆ using (Row; Matrix; dot; Kernel; Field)
open import LinearAlgebra.DotSwap isField₁₆ _≟_ inverse₁₆ using (dot-swap)
open import LinearAlgebra.FieldIntegral isField₁₆ inverse₁₆ using (integral)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_*_; zeroˡ; zeroʳ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

nontrivial₁₆ : k1 ≢ k0
nontrivial₁₆ ()

import LinearAlgebra.KernelCircuits isField₁₆ _≟_ inverse₁₆ nontrivial₁₆ as KC
import LinearAlgebra.KernelCircuitsLocal isField₁₆ _≟_ inverse₁₆ nontrivial₁₆ as KL
module C = KL.C S


------------------------------------------------------------------------
-- the finite checks

-- the binary form given by the j-th binary vector, and x as a vector
col : Fin 15 → Row 4
col j r = B r j

xcol : Row 4
xcol r = S r zero

abstract
 x-nonzero : ∀ p → dot (col p) xcol ≢ k0
 x-nonzero = toWitness {a? = all? (λ p → ¬? (dot (col p) xcol ≟ k0))} _

 orth-all : ∀ a b c → ∃ λ p → dot (col p) (col a) ≡ k0 × dot (col p) (col b) ≡ k0 × dot (col p) (col c) ≡ k0
 orth-all = toWitness {a? = all? λ a → all? λ b → all? λ c →
   any? λ p → (dot (col p) (col a) ≟ k0) ×? ((dot (col p) (col b) ≟ k0) ×? (dot (col p) (col c) ≟ k0))} _

------------------------------------------------------------------------
-- supports of at most 3 entries are contained in a triple

module Cover where
  triple : ∀ (xs : List (Fin 15)) → length xs ≤ 3 →
    ∃ λ a → ∃ λ b → ∃ λ c → ∀ i → i ∈ xs → i ≡ a ⊎ i ≡ b ⊎ i ≡ c
  triple [] _ = zero , zero , zero , λ i ()
  triple (a ∷ []) _ = a , a , a , λ { i (here e) → inj₁ e }
  triple (a ∷ b ∷ []) _ = a , b , b , λ { i (here e) → inj₁ e ; i (there (here e)) → inj₂ (inj₁ e) }
  triple (a ∷ b ∷ c ∷ []) _ = a , b , c , λ
    { i (here e) → inj₁ e ; i (there (here e)) → inj₂ (inj₁ e) ; i (there (there (here e))) → inj₂ (inj₂ e) }
  triple (_ ∷ _ ∷ _ ∷ _ ∷ _) (s≤s (s≤s (s≤s ())))


------------------------------------------------------------------------
-- a sum whose terms vanish except the first

dot-head : ∀ {n} (u c : Row (suc n)) → (∀ j → u (suc j) * c (suc j) ≡ k0) → dot u c ≡ u zero * c zero
dot-head {n} u c z =
  trans (cong (u zero * c zero +_) (trans (sum-cong-≋ {n} z) (sum-zero n))) (+-identityʳ _)
  where open CommutativeRing Field using (_+_)

------------------------------------------------------------------------
-- main lemma

open Cover using (triple)
nnz : ∀ {m} → Row m → ℕ
nnz = C.nnz (KL.smaller? S)


-- the form φ kills all columns of Sm in the support of c, but not column 0: then c₀ = 0
generic : ∀ {n} (Sm : Matrix 4 (suc n)) (φ : Row 4) (c : Row (suc n)) → Kernel Sm c →
  (∀ j → c (suc j) ≢ k0 → dot φ (λ r → Sm r (suc j)) ≡ k0) → dot φ (λ r → Sm r zero) ≢ k0 → c zero ≡ k0
generic {n} Sm φ c ker kills nz0 with c zero ≟ k0
... | yes e = e
... | no nz = ⊥-elim (integral {dot φ (λ r → Sm r zero)} {c zero} nz0 nz (trans (sym (dot-head u c tails)) total))
  where
  u : Row (suc n)
  u i = dot φ (λ r → Sm r i)
  total : dot u c ≡ k0
  total = trans (dot-swap φ Sm c) (KC.dot-zeroʳ φ _ ker)
  tails : ∀ j → u (suc j) * c (suc j) ≡ k0
  tails j with c (suc j) ≟ k0
  ... | yes e = trans (cong (u (suc j) *_) e) (zeroʳ (u (suc j)))
  ... | no ne = trans (cong (_* c (suc j)) (kills j ne)) (zeroˡ (c (suc j)))

private
  core : ∀ (c : Row 16) → Kernel S c → c zero ≢ k0 → ∀ (a b d : Fin 15) p →
    dot (col p) (col a) ≡ k0 → dot (col p) (col b) ≡ k0 → dot (col p) (col d) ≡ k0 →
    (∀ j → c (suc j) ≢ k0 → j ≡ a ⊎ j ≡ b ⊎ j ≡ d) → ⊥
  core c ker nz a b d p oa ob od sub = nz (generic S (col p) c ker kills (x-nonzero p))
    where
    kills : ∀ j → c (suc j) ≢ k0 → dot (col p) (λ r → S r (suc j)) ≡ k0
    kills j nj = zj (sub j nj)
      where
      zj : j ≡ a ⊎ j ≡ b ⊎ j ≡ d → dot (col p) (λ r → S r (suc j)) ≡ k0
      zj (inj₁ refl) = oa
      zj (inj₂ (inj₁ refl)) = ob
      zj (inj₂ (inj₂ refl)) = od

  tail≤3 : ∀ (c : Row 16) → c zero ≢ k0 → nnz c ≤ 4 → nnz (λ j → c (suc j)) ≤ 3
  tail≤3 c nz le = ≤-pred (subst (λ t → t ℕ.+ nnz (λ j → c (suc j)) ≤ 4) (C.ind-nz (KL.smaller? S) nz) le)

  step₂ : ∀ (c : Row 16) → Kernel S c → c zero ≢ k0 → ∀ (a b d : Fin 15) →
    (∀ j → c (suc j) ≢ k0 → j ≡ a ⊎ j ≡ b ⊎ j ≡ d) →
    (∃ λ p → dot (col p) (col a) ≡ k0 × dot (col p) (col b) ≡ k0 × dot (col p) (col d) ≡ k0) → ⊥
  step₂ c ker nz a b d sub (p , oa , ob , od) = core c ker nz a b d p oa ob od sub

  step₁ : ∀ (c : Row 16) → Kernel S c → c zero ≢ k0 → ∀ (xs : List (Fin 15)) →
    (∃ λ a → ∃ λ b → ∃ λ d → ∀ i → i ∈ xs → i ≡ a ⊎ i ≡ b ⊎ i ≡ d) →
    (∀ j → c (suc j) ≢ k0 → j ∈ xs) → ⊥
  step₁ c ker nz xs (a , b , d , sub) cov =
    step₂ c ker nz a b d (λ j nj → sub j (cov j nj)) (orth-all a b d)

  step : ∀ (c : Row 16) → Kernel S c → c zero ≢ k0 → ∀ (xs : List (Fin 15)) → length xs ≤ 3 →
    (∀ j → c (suc j) ≢ k0 → j ∈ xs) → ⊥
  step c ker nz xs len cov = step₁ c ker nz xs (triple xs len) cov

  contra : ∀ (c : Row 16) → Kernel S c → nnz c ≤ 4 → c zero ≢ k0 → ⊥
  contra c ker le nz = fin (C.cover (KL.smaller? S) (λ j → c (suc j)) 3 (tail≤3 c nz le))
    where
    fin : (∃ λ (xs : List (Fin 15)) → length xs ≤ 3 × (∀ j → c (suc j) ≢ k0 → j ∈ xs)) → ⊥
    fin (xs , len , cov) = step c ker nz xs len cov

-- No relation of S with at most 4 nonzero entries involves x.
x-free : ∀ (c : Row 16) → Kernel S c → nnz c ≤ 4 → c zero ≡ k0
x-free c ker le = go (c zero ≟ k0)
  where
  go : Dec (c zero ≡ k0) → c zero ≡ k0
  go (yes e) = e
  go (no ne) = ⊥-elim (contra c ker le ne)
