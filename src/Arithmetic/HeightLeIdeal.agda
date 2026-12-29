{-# OPTIONS --safe --without-K #-}
-- Ideal-wise heights over ℤ[√d].
--
-- At a prime p = base q, a `ValSystem` lists the prime ideals 𝔭ᵢ above p by residue degrees fᵢ and gives additive
-- valuations vᵢ(a) on elements of nonzero norm with  Σ fᵢ·vᵢ(a) = v_p(N a)  (the local form of
-- `Arithmetic.QuadraticNormProduct.PrimeData`; `norm-product-admissible` is its product over a covering list).
--
-- For y_q = a_q/D_q ∈ K = ℚ(√d), `HeightLeI Sys C y` bounds the pole of y_q at every ideal separately:
--   vᵢ(D_q) ≤ vᵢ(a_q) + eᵢ,    local height h_q = Σ fᵢ·eᵢ,    A·∏_{q∈S} p^{h_q} ≤ C  for all lists S of distinct primes.
-- Laws: `oneI`, `mulI`, `powI`, `prodI`, `monoI`.
-- `toK : HeightLeI Sys C y → HeightLeK C y`: the ideal-wise bound is the stronger notion. Summing the ideal bounds with
-- the weights fᵢ gives v_p(D_q²) ≤ v_p(N a_q) + h_q, which is the local condition on the norm N(y_q) = N(a_q)/D_q².
-- The converse fails: a bound on the norm constrains only Σ fᵢ·vᵢ, not each vᵢ.
-- `nonneg-of-oneI : HeightLeI Sys C 1 → 1 ≤ C` follows from `nonneg-of-oneK` (product formula for ℚ).
module Arithmetic.HeightLeIdeal where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_; _+_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; *-monoʳ-∣)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (∣_∣ to ∣_∣ᶻ; _*_ to _*ᶻ_; _-_ to _-ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (∣⇒∣ᵤ; ∣ᵤ⇒∣)
open import Data.Integer.Divisibility.Signed using () 
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base; Primes; budget)
open import Arithmetic.BudgetLaws using (budget-+; budget-zero)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; _⊗_; norm; norm-mul; Regular; regular-mul; w)
open import Arithmetic.QuadraticSplitPrime using (pw; module Local)
open import Arithmetic.RationalProductFormula using (val)
open import Arithmetic.HeightLeRational as HR using (oneᵠ; _*ᵠ_)
open HR.Q using (num; den)
open import Arithmetic.HeightLeQuadratic
open K

------------------------------------------------------------------------
-- Finite sums

∑ : ∀ {n} → (Fin n → ℕ) → ℕ
∑ {zero} g = 0
∑ {suc n} g = g zero + ∑ (λ i → g (suc i))

∑-cong : ∀ {n} {g g′ : Fin n → ℕ} → (∀ i → g i ≡ g′ i) → ∑ g ≡ ∑ g′
∑-cong {zero} _ = refl
∑-cong {suc n} e = P.cong₂ _+_ (e zero) (∑-cong (λ i → e (suc i)))

∑-mono : ∀ {n} {g g′ : Fin n → ℕ} → (∀ i → g i ≤ g′ i) → ∑ g ≤ ∑ g′
∑-mono {zero} _ = ℕ.z≤n
∑-mono {suc n} e = NP.+-mono-≤ (e zero) (∑-mono (λ i → e (suc i)))

swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
swap4 a b c d = P.trans (NP.+-assoc a b (c + d)) (P.trans (P.cong (λ z → a + z) (P.trans (P.sym (NP.+-assoc b c d))
  (P.trans (P.cong (λ z → z + d) (NP.+-comm b c)) (NP.+-assoc c b d)))) (P.sym (NP.+-assoc a c (b + d))))

∑-zero : ∀ {n} → ∑ {n} (λ _ → 0) ≡ 0
∑-zero {zero} = refl
∑-zero {suc n} = ∑-zero {n}

∑-+ : ∀ {n} (g g′ : Fin n → ℕ) → ∑ (λ i → g i + g′ i) ≡ ∑ g + ∑ g′
∑-+ {zero} g g′ = refl
∑-+ {suc n} g g′ = P.trans (P.cong (λ z → (g zero + g′ zero) + z) (∑-+ (λ i → g (suc i)) (λ i → g′ (suc i))))
  (swap4 (g zero) (g′ zero) (∑ λ i → g (suc i)) (∑ λ i → g′ (suc i)))

------------------------------------------------------------------------
-- Valuation systems

record ValSystem (d : ℤ) (q : ℕ) : Set where
  field
    n : ℕ
    f : Fin n → ℕ
    v : ∀ a → Regular {d} a → Fin n → ℕ
    v-irr : ∀ a (r r′ : Regular a) i → v a r i ≡ v a r′ i
    v-mul : ∀ a b (ra : Regular a) (rb : Regular b) i → v (a ⊗ b) (regular-mul a b ra rb) i ≡ v a ra i + v b rb i
    sum : ∀ a (ra : Regular a) → ∑ (λ i → f i * v a ra i) ≡ w q a ra
open ValSystem

-- The integer D ≥ 1 as an element of ℤ[√d].
Dc : ∀ {d} → K d → Z[√ d ]
Dc z = (+ denom z) +√ (+ 0)

private
  nz : ∀ {m} → m ≢ 0 → NonZero m
  nz r = ℕ.>-nonZero (NP.n≢0⇒n>0 r)

  norm-D : ∀ d D → norm {d} ((+ D) +√ (+ 0)) ≡ + D *ᶻ + D
  norm-D d D = go d (+ D)
    where go : ∀ d x → x *ᶻ x -ᶻ d *ᶻ (+ 0 *ᶻ + 0) ≡ x *ᶻ x
          go = solve-∀

  ∣norm-D∣ : ∀ d D → ∣ norm {d} ((+ D) +√ (+ 0)) ∣ᶻ ≡ D ℕ.* D
  ∣norm-D∣ d D = P.trans (P.cong ∣_∣ᶻ (norm-D d D)) (ZP.∣i*j∣≡∣i∣*∣j∣ (+ D) (+ D))

regD : ∀ {d} (z : K d) → Regular (Dc z)
regD {d} z e = ℕ.≢-nonZero⁻¹ (denom z * denom z) {{NP.m*n≢0 (denom z) (denom z)}} (P.trans (P.sym (∣norm-D∣ d (denom z))) e)
  where instance _ = denom-nz z

-- Dc is multiplicative.
Dc-mul : ∀ {d} (z z′ : K d) → Dc (z *ᴷ z′) ≡ Dc z ⊗ Dc z′
Dc-mul {d} z z′ = P.cong₂ _+√_ (P.trans (ZP.pos-* (denom z) (denom z′)) (P.sym (lem1 d (+ denom z) (+ denom z′))))
                               (P.sym (lem2 (+ denom z) (+ denom z′)))
  where lem1 : ∀ d x y → x *ᶻ y ℤ.+ d *ᶻ (+ 0 *ᶻ + 0) ≡ x *ᶻ y
        lem1 = solve-∀
        lem2 : ∀ x y → x *ᶻ + 0 ℤ.+ + 0 *ᶻ y ≡ + 0
        lem2 = solve-∀

------------------------------------------------------------------------
-- The ideal-wise height

private
  swap* : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  swap* = +-*-Solver.solve 4 (λ a b c d → (a +-*-Solver.:* b) +-*-Solver.:* (c +-*-Solver.:* d) +-*-Solver.:= (a +-*-Solver.:* c) +-*-Solver.:* (b +-*-Solver.:* d)) refl

  v-subst : ∀ {d q} (S : ValSystem d q) {a b} (eq : a ≡ b) (r : Regular a) (r′ : Regular b) i → v S a r i ≡ v S b r′ i
  v-subst S refl r r′ i = v-irr S _ r r′ i

  norm-one : ∀ d → norm {d} ((+ 1) +√ (+ 0)) ≡ + 1
  norm-one d = go d
    where go : ∀ d → + 1 *ᶻ + 1 -ᶻ d *ᶻ (+ 0 *ᶻ + 0) ≡ + 1
          go = solve-∀

regOne : ∀ {d} → Regular {d} ((+ 1) +√ (+ 0))
regOne {d} e with P.trans (P.sym (P.cong ∣_∣ᶻ (norm-one d))) e
... | ()

record HeightLeI {d} (Sys : ∀ q → Prime (base q) → ValSystem d q) (C : ℕ) (y : FamilyK d) : Set where
  field
    regN : ∀ q → Regular (elt (y q))
    e : ∀ q (pp : Prime (base q)) → Fin (n (Sys q pp)) → ℕ
    pole : ∀ q pp i → v (Sys q pp) (Dc (y q)) (regD (y q)) i ≤ v (Sys q pp) (elt (y q)) (regN q) i + e q pp i
    A : ℕ
    A≥1 : 1 ≤ A
    h : ℕ → ℕ
    h-eq : ∀ q pp → h q ≡ ∑ (λ i → f (Sys q pp) i * e q pp i)
    bound : ∀ S → Primes S → Unique S → A * budget h S ≤ C
open HeightLeI

oneI : ∀ {d} {Sys : ∀ q → Prime (base q) → ValSystem d q} → HeightLeI Sys 1 (λ _ → oneᴷ {d})
oneI {d} {Sys = Sys} = record
  { regN = λ _ → regOne {d} ; e = λ _ _ _ → 0
  ; pole = λ q pp i → NP.≤-reflexive (P.trans (v-irr (Sys q pp) ((+ 1) +√ (+ 0)) (regD (oneᴷ {d})) (regOne {d}) i) (P.sym (NP.+-identityʳ _)))
  ; A = 1 ; A≥1 = NP.≤-refl ; h = λ _ → 0
  ; h-eq = λ q pp → P.sym (P.trans (∑-cong (λ i → NP.*-zeroʳ (f (Sys q pp) i))) (∑-zero {n (Sys q pp)}))
  ; bound = λ S _ _ → NP.≤-reflexive (P.trans (NP.*-identityˡ _) (budget-zero S)) }

mulI : ∀ {d C C′} {Sys : ∀ q → Prime (base q) → ValSystem d q} {y y′ : FamilyK d} →
  HeightLeI Sys C y → HeightLeI Sys C′ y′ → HeightLeI Sys (C * C′) (λ q → y q *ᴷ y′ q)
mulI {d} {C} {C′} {Sys} {y} {y′} X Y = record
  { regN = λ q → regular-mul (elt (y q)) (elt (y′ q)) (regN X q) (regN Y q)
  ; e = λ q pp i → e X q pp i + e Y q pp i
  ; pole = pole-mul
  ; A = A X * A Y ; A≥1 = NP.*-mono-≤ (A≥1 X) (A≥1 Y)
  ; h = λ q → h X q + h Y q
  ; h-eq = λ q pp → P.trans (P.cong₂ _+_ (h-eq X q pp) (h-eq Y q pp))
      (P.sym (P.trans (∑-cong (λ i → NP.*-distribˡ-+ (f (Sys q pp) i) (e X q pp i) (e Y q pp i)))
                      (∑-+ (λ i → f (Sys q pp) i * e X q pp i) (λ i → f (Sys q pp) i * e Y q pp i))))
  ; bound = λ S ps us → NP.≤-trans (NP.≤-reflexive (eq S)) (NP.*-mono-≤ (bound X S ps us) (bound Y S ps us))
  }
  where
  pole-mul : ∀ q pp i → v (Sys q pp) (Dc (y q *ᴷ y′ q)) (regD (y q *ᴷ y′ q)) i
    ≤ v (Sys q pp) (elt (y q) ⊗ elt (y′ q)) (regular-mul (elt (y q)) (elt (y′ q)) (regN X q) (regN Y q)) i + (e X q pp i + e Y q pp i)
  pole-mul q pp i = NP.≤-trans (NP.≤-reflexive (P.trans
      (v-subst (Sys q pp) (Dc-mul (y q) (y′ q)) (regD (y q *ᴷ y′ q)) (regular-mul (Dc (y q)) (Dc (y′ q)) (regD (y q)) (regD (y′ q))) i)
      (v-mul (Sys q pp) (Dc (y q)) (Dc (y′ q)) (regD (y q)) (regD (y′ q)) i)))
    (NP.≤-trans (NP.+-mono-≤ (pole X q pp i) (pole Y q pp i))
      (NP.≤-reflexive (P.trans (swap4 (v (Sys q pp) (elt (y q)) (regN X q) i) (e X q pp i) (v (Sys q pp) (elt (y′ q)) (regN Y q) i) (e Y q pp i)) (P.cong (λ z → z + (e X q pp i + e Y q pp i))
        (P.sym (v-mul (Sys q pp) (elt (y q)) (elt (y′ q)) (regN X q) (regN Y q) i))))))
  eq : ∀ S → (A X * A Y) * budget (λ q → h X q + h Y q) S ≡ (A X * budget (h X) S) * (A Y * budget (h Y) S)
  eq S = P.trans (P.cong ((A X * A Y) *_) (budget-+ (h X) (h Y) S)) (swap* (A X) (A Y) (budget (h X) S) (budget (h Y) S))

powI : ∀ {d C} {Sys : ∀ q → Prime (base q) → ValSystem d q} {y : FamilyK d} →
  HeightLeI Sys C y → ∀ n → HeightLeI Sys (C ℕ.^ n) (λ q → y q ^ᴷ n)
powI X zero = oneI
powI {C = C} {y = y} X (suc n) = mulI {C = C} {C ℕ.^ n} {y = y} {λ q → y q ^ᴷ n} X (powI X n)

prodI : ∀ {d} {Sys : ∀ q → Prime (base q) → ValSystem d q} {I : Set} (xs : List I) (C : I → ℕ) (y : I → FamilyK d) →
  (∀ i → HeightLeI Sys (C i) (y i)) →
  HeightLeI Sys (foldr _*_ 1 (map C xs)) (λ q → foldr _*ᴷ_ oneᴷ (map (λ i → y i q) xs))
prodI [] C y X = oneI
prodI {Sys = Sys} (i ∷ xs) C y X =
  mulI {C = C i} {foldr _*_ 1 (map C xs)} {Sys} {y i} {λ q → foldr _*ᴷ_ oneᴷ (map (λ j → y j q) xs)} (X i) (prodI xs C y X)

-- A larger bound.
monoI : ∀ {d C C′} {Sys : ∀ q → Prime (base q) → ValSystem d q} {y : FamilyK d} →
  HeightLeI Sys C y → C ≤ C′ → HeightLeI Sys C′ y
monoI X le = record { regN = regN X ; e = e X ; pole = pole X ; A = A X ; A≥1 = A≥1 X ; h = h X ; h-eq = h-eq X
  ; bound = λ S ps us → NP.≤-trans (bound X S ps us) le }

------------------------------------------------------------------------
-- The ideal-wise bound implies the norm bound

private
  nz-reg : ∀ {d} (a : Z[√ d ]) → Regular a → NonZero ∣ norm a ∣ᶻ
  nz-reg a r = ℕ.>-nonZero (NP.n≢0⇒n>0 r)

  -- Σ fᵢ·vᵢ(D) ≤ Σ fᵢ·vᵢ(a) + Σ fᵢ·eᵢ.
  weighted : ∀ {d q} (S : ValSystem d q) (a D : Z[√ d ]) (ra : Regular a) (rD : Regular D) (e : Fin (n S) → ℕ) →
    (∀ i → v S D rD i ≤ v S a ra i + e i) → w q D rD ≤ w q a ra + ∑ (λ i → f S i * e i)
  weighted {q = q} S a D ra rD e p = NP.≤-trans (NP.≤-reflexive (P.sym (sum S D rD)))
    (NP.≤-trans (∑-mono (λ i → NP.*-monoʳ-≤ (f S i) (p i)))
      (NP.≤-reflexive (P.trans (∑-cong (λ i → NP.*-distribˡ-+ (f S i) (v S a ra i) (e i)))
        (P.trans (∑-+ (λ i → f S i * v S a ra i) (λ i → f S i * e i)) (P.cong (λ z → z + ∑ (λ i → f S i * e i)) (sum S a ra))))))

  local-ideal : ∀ {d} q → Prime (base q) → (S : ValSystem d q) (z : K d) (rN : Regular (elt z)) (e : Fin (n S) → ℕ) →
    (∀ i → v S (Dc z) (regD z) i ≤ v S (elt z) rN i + e i) →
    ∀ k → base q ℕ.^ k ∣ denom z * denom z → base q ℕ.^ k ∣ base q ℕ.^ ∑ (λ i → f S i * e i) * ∣ norm (elt z) ∣ᶻ
  local-ideal {d} q pp S z rN e p k div =
    ∣-trans (∣⇒∣ᵤ (pw-mono {k} {H ℕ.+ W} k≤)) (P.subst (λ x → x ∣ base q ℕ.^ H * ∣ norm (elt z) ∣ᶻ) (P.sym (NP.^-distribˡ-+-* (base q) H W)) (*-monoʳ-∣ (base q ℕ.^ H) Wdiv))
    where
    open Local q
    instance
      nzD : NonZero (denom z)
      nzD = denom-nz z
      nzDD : NonZero (denom z * denom z)
      nzDD = NP.m*n≢0 (denom z) (denom z)
      nzN : NonZero ∣ norm (elt z) ∣ᶻ
      nzN = nz-reg (elt z) rN
      nzDc : NonZero ∣ norm (Dc z) ∣ᶻ
      nzDc = nz-reg (Dc z) (regD z)
    H W : ℕ
    H = ∑ {n S} (λ i → f S i * e i)
    W = w q (elt z) rN
    k≤D : k ≤ val q (denom z * denom z)
    k≤D = dvd≤ (+ (denom z * denom z)) k (∣ᵤ⇒∣ div)
    k≤ : k ≤ H ℕ.+ W
    k≤ = NP.≤-trans k≤D (NP.≤-trans (NP.≤-reflexive (val-cong {{nzDD}} {{nzDc}} (P.sym (∣norm-D∣ d (denom z)))))
           (NP.≤-trans (weighted S (elt z) (Dc z) rN (regD z) e p) (NP.≤-reflexive (NP.+-comm W H))))
    Wdiv : base q ℕ.^ W ∣ ∣ norm (elt z) ∣ᶻ
    Wdiv = ∣⇒∣ᵤ (≤dvd (norm (elt z)) W NP.≤-refl)

toK : ∀ {d C} {Sys : ∀ q → Prime (base q) → ValSystem d q} {y : FamilyK d} → HeightLeI Sys C y → HeightLeK C y
toK {Sys = Sys} {y} X = record
  { H = oneᵠ ; nonzero = λ () ; A = A X
  ; arch = NP.≤-trans (A≥1 X) (NP.≤-reflexive (P.sym (NP.*-identityʳ _)))
  ; h = h X
  ; local = λ q pp k div → P.subst (λ H → base q ℕ.^ k ∣ base q ℕ.^ H * ∣ (+ 1) *ᶻ norm (elt (y q)) ∣ᶻ) (P.sym (h-eq X q pp))
      (P.subst (λ z → base q ℕ.^ k ∣ base q ℕ.^ ∑ (λ i → f (Sys q pp) i * e X q pp i) * ∣ z ∣ᶻ) (P.sym (ZP.*-identityˡ (norm (elt (y q)))))
        (local-ideal q pp (Sys q pp) (y q) (regN X q) (e X q pp) (pole X q pp) k (P.subst (base q ℕ.^ k ∣_) (NP.*-identityˡ _) div)))
  ; bound = bound X }

-- The constant 1 has ideal-wise height at least 1.
nonneg-of-oneI : ∀ {d C} {Sys : ∀ q → Prime (base q) → ValSystem d q} → HeightLeI Sys C (λ _ → oneᴷ {d}) → 1 ≤ C
nonneg-of-oneI {d} {C} {Sys} X = nonneg-of-oneK {d} {C} (toK {d} {C} {Sys} {λ _ → oneᴷ {d}} X)
