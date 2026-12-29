{-# OPTIONS --safe --without-K #-}
-- Paper 25, Proposition 3.3 (ATG review N13), part 2.  Over 𝔽₁₆ let S be the family of the 15 nonzero binary
-- vectors of 𝔽₂⁴ and x = (1, α, α², α³), α⁴ = α + 1 (`CircuitQuotientExample`).  W = W_{≤3} is the span, in the
-- space 𝔽₁₆¹⁶ of coefficient vectors, of the circuits of the relation space ker S with at most 4 nonzero entries.
--
--   W-is-K1 :  c ∈ W_{≤3}  ⇔  S c = 0 and c_x = 0.
--
-- (⇒) is `CircuitQuotientBinary.x-free`.  (⇐) For j not a power of 2 let R j = e_j + Σ e_{2^r} (r over the set bits
-- of j), a relation of S.  Subtracting c_j R j from c clears coordinate j and leaves the other non-powers unchanged
-- (`step`, `peel`).  What remains is a relation vanishing off the powers of 2 and at x, hence zero (`vanish`: row r of S
-- isolates the coordinate 2^r).  So c is a combination of the R j.  Ten of them have at most 4 nonzero entries and lie
-- in W by `kernel-local`; R 15 = {1,2,4,8,15} is the sum of {7,8,15} and {1,2,4,7}.
-- K1 ≅ ker B (`K1→B`, `B→K1`), so dim W = nullity B = 11 (`dim-W`) and the quotient 𝔽₁₆¹⁶ / W has dimension
-- 16 - 11 = 5, while S has rank 4 (`rank-S`): the quotient of the relation space by W_{≤k} preserves local rank
-- (`KernelCircuitsLocal.kernel-local`)
-- but not global rank.
module LinearAlgebra.CircuitQuotient where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_)
open import Data.Nat.Properties using (_≤?_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin using (#_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.List.Membership.DecPropositional (_≟_ {16}) using (_∈?_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (toWitness; _⊎?_; _×?_; _→-dec_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.F16
open import LinearAlgebra.CircuitQuotientExample using (S; B; nullity-S; nullity-B; bitat)
open import LinearAlgebra.CircuitQuotientBinary
  using (x-free; nontrivial₁₆; dot-head; nnz; module C)
open import LinearAlgebra.Elimination isField₁₆ _≟_ inverse₁₆ using (Row; Matrix; dot; Kernel; Field; module Solve)
import LinearAlgebra.KernelCircuitsLocal isField₁₆ _≟_ inverse₁₆ nontrivial₁₆ as KL
import LinearAlgebra.KernelBasis isField₁₆ inverse₁₆ nontrivial₁₆ as KB
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_*_; zeroˡ; zeroʳ; +-identityˡ; +-identityʳ; +-assoc; *-identityˡ; *-identityʳ)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Bool.Base using (if_then_else_; _∨_)
open import Relation.Nullary using (does)

sm = KL.smaller? S

-- K1: relations of S whose x-coordinate vanishes; they are the relations of the binary matrix B
K1 : Row 16 → Set
K1 c = Kernel S c × c zero ≡ k0

ext : Row 15 → Row 16
ext v zero = k0
ext v (suc i) = v i

tl : Row 16 → Row 15
tl c i = c (suc i)

ext-dot : ∀ r (v : Row 15) → dot (S r) (ext v) ≡ dot (B r) v
ext-dot r v = trans (cong (_+₁₆ dot (B r) v) (zeroʳ (S r zero))) (+-identityˡ _)

ext-tl : ∀ {c} → c zero ≡ k0 → ∀ i → c i ≡ ext (tl c) i
ext-tl e zero = e
ext-tl e (suc i) = refl

-- K1 ≅ ker B, so dim W = nullity B
K1→B : ∀ {c} → K1 c → Kernel B (tl c)
K1→B {c} (ker , e) r = trans (sym (ext-dot r (tl c))) (KL.Lresp S {c} {ext (tl c)} (ext-tl e) ker r)

B→K1 : ∀ {v} → Kernel B v → K1 (ext v)
B→K1 {v} kb = (λ r → trans (ext-dot r v) (kb r)) , refl

------------------------------------------------------------------------
-- W ⊆ K1

W : Row 16 → Set
W = C.W sm 3

W⊆K1 : ∀ {c} → C.Span sm (C.Circ≤ sm 4) c → K1 c
W⊆K1 C.nil = KL.L0 S , refl
W⊆K1 {c} (C.gen ((ker , _) , le)) = ker , x-free c ker le
W⊆K1 (C.add {c} {d} s t) = go {c} {d} (W⊆K1 s) (W⊆K1 t)
  where
  go : ∀ {c d} → K1 c → K1 d → K1 (λ i → c i +₁₆ d i)
  go {c} {d} (ks , es) (kt , et) = KL.L+ S {c} {d} ks kt , trans (cong₂ _+₁₆_ es et) refl
W⊆K1 (C.scale a {c} s) = go {c} (W⊆K1 s)
  where
  go : ∀ {c} → K1 c → K1 (λ i → a *₁₆ c i)
  go {c} (ks , es) = KL.L* S a {c} ks , trans (cong (a *₁₆_) es) (zeroʳ a)
W⊆K1 (C.resp {c} {d} e s) = go {c} {d} (W⊆K1 s) e
  where
  go : ∀ {c d} → K1 c → (∀ i → c i ≡ d i) → K1 d
  go {c} {d} (ks , es) e = KL.Lresp S {c} {d} e ks , trans (sym (e zero)) es

------------------------------------------------------------------------
-- K1 ⊆ W

-- indicator vectors of {1,2,4,8,15} = {7,8,15} + {1,2,4,7} (the entries 7 cancel)
private
  ind5 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K
  ind5 a b c d e n = if does (n ≟ℕ a) ∨ does (n ≟ℕ b) ∨ does (n ≟ℕ c) ∨ does (n ≟ℕ d) ∨ does (n ≟ℕ e) then k1 else k0

v15 t3 d4 : Row 16
v15 i = ind5 1 2 4 8 15 (toℕ i)
t3 i = ind5 7 8 15 15 15 (toℕ i)
d4 i = ind5 1 2 4 7 7 (toℕ i)

abstract
  split-v15 : ∀ i → v15 i ≡ t3 i +₁₆ d4 i
  split-v15 = toWitness {a? = all? λ i → v15 i ≟ (t3 i +₁₆ d4 i)} _

-- a relation of S with at most 4 nonzero entries lies in W
small-W : ∀ {v} → Kernel S v → nnz v ≤ 4 → W v
small-W {v} ker le = proj₁ (KL.kernel-local S {3} {v} le) ker

abstract
  ker-t3 : Kernel S t3
  ker-t3 = toWitness {a? = all? λ r → dot (S r) t3 ≟ k0} _

abstract
  ker-d4 : Kernel S d4
  ker-d4 = toWitness {a? = all? λ r → dot (S r) d4 ≟ k0} _

W-v15 : W v15
W-v15 = C.resp {c = λ i → t3 i +₁₆ d4 i} {d = v15} (λ i → sym (split-v15 i))
  (C.add {c = t3} {d = d4} (small-W ker-t3 (toWitness {a? = nnz t3 ≤? 4} _))
                           (small-W ker-d4 (toWitness {a? = nnz d4 ≤? 4} _)))

-- Relations R j = e_j + Σ_{bit r of j is set} e_{2^r}, j not a power of 2, and their span.

pr : Fin 4 → Fin 16
pr zero = # 1
pr (suc zero) = # 2
pr (suc (suc zero)) = # 4
pr (suc (suc (suc zero))) = # 8

NP : List (Fin 16)
NP = # 3 ∷ # 5 ∷ # 6 ∷ # 7 ∷ # 9 ∷ # 10 ∷ # 11 ∷ # 12 ∷ # 13 ∷ # 14 ∷ # 15 ∷ []

pw : Fin 16 → ℕ → K
pw i n = if does (toℕ i ≟ℕ 1) then bitat zero n
  else if does (toℕ i ≟ℕ 2) then bitat (suc zero) n
  else if does (toℕ i ≟ℕ 4) then bitat (suc (suc zero)) n
  else if does (toℕ i ≟ℕ 8) then bitat (suc (suc (suc zero))) n
  else k0

R : Fin 16 → Row 16
R j i = if does (toℕ i ≟ℕ toℕ j) then k1 else pw i (toℕ j)

abstract
  kerR : ∀ j → j ∈ NP → ∀ r → dot (S r) (R j) ≡ k0
  kerR = toWitness {a? = all? λ j → (j ∈? NP) →-dec all? (λ r → dot (S r) (R j) ≟ k0)} _

  R0 : ∀ j → j ∈ NP → R j zero ≡ k0
  R0 = toWitness {a? = all? λ j → (j ∈? NP) →-dec (R j zero ≟ k0)} _

  Rfar : ∀ j → j ∈ NP → ∀ l → l ∈ NP → l ≡ j ⊎ R j l ≡ k0
  Rfar = toWitness {a? = all? λ j → (j ∈? NP) →-dec all? (λ l → (l ∈? NP) →-dec ((l ≟ j) ⊎? (R j l ≟ k0)))} _

  Rsmall : ∀ j → j ∈ NP → nnz (R j) ≤ 4 ⊎ (∀ i → R j i ≡ v15 i)
  Rsmall = toWitness {a? = all? λ j → (j ∈? NP) →-dec ((nnz (R j) ≤? 4) ⊎? all? (λ i → R j i ≟ v15 i))} _

abstract
  R-self : ∀ j → R j j ≡ k1
  R-self = toWitness {a? = all? λ j → R j j ≟ k1} _

abstract
  char2 : ∀ a → a +₁₆ a ≡ k0
  char2 = toWitness {a? = all? λ a → (a +₁₆ a) ≟ k0} _

cancel : ∀ a t → (a +₁₆ t) +₁₆ t ≡ a
cancel a t = trans (+-assoc a t t) (trans (cong (a +₁₆_) (char2 t)) (+-identityʳ a))

-- the four powers of 2 carry the pivots
abstract
  pow-facts : ∀ r r′ → r′ ≡ r ⊎ S r (pr r′) ≡ k0
  pow-facts = toWitness {a? = all? λ r → all? λ r′ → (r′ ≟ r) ⊎? (S r (pr r′) ≟ k0)} _

abstract
  pow-pivot : ∀ r → S r (pr r) ≡ k1
  pow-pivot = toWitness {a? = all? λ r → S r (pr r) ≟ k1} _

abstract
  cover : ∀ i → i ∈ NP ⊎ (i ≡ zero ⊎ ∃ λ r → i ≡ pr r)
  cover = toWitness {a? = all? λ i → (i ∈? NP) ⊎? ((i ≟ zero) ⊎? any? (λ r → i ≟ pr r))} _

R∈W : ∀ j → j ∈ NP → W (R j)
R∈W j m = go (kerR j m) (Rsmall j m)
  where
  go : Kernel S (R j) → nnz (R j) ≤ 4 ⊎ (∀ i → R j i ≡ v15 i) → W (R j)
  go ker (inj₁ le) = small-W ker le
  go ker (inj₂ e) = C.resp (λ i → sym (e i)) W-v15

dot-only : ∀ {n} (u y : Row n) (p : Fin n) → (∀ i → i ≢ p → u i * y i ≡ k0) → dot u y ≡ u p * y p
dot-only {suc n} u y zero z = dot-head u y (λ j → z (suc j) (λ ()))
dot-only {suc n} u y (suc p) z =
  trans (cong₂ _+₁₆_ (z zero (λ ())) (dot-only (λ i → u (suc i)) (λ i → y (suc i)) p (λ i ne → z (suc i) (λ { refl → ne refl }))))
        (+-identityˡ _)

-- peeling the coordinates in L: subtract c_j R j
step : ∀ j L → (∀ {l} → l ∈ j ∷ L → l ∈ NP) → ∀ {c} → K1 c →
  (∃ λ c′ → K1 c′ × (∀ {l} → l ∈ L → c′ l ≡ k0) × (W c′ → W c)) →
  ∃ λ c″ → K1 c″ × (∀ {l} → l ∈ j ∷ L → c″ l ≡ k0) × (W c″ → W c)
step j L sub {c} k (c′ , (ker , e) , cl , back) =
  c″ , (ker″ , e″) , cl″ , back″
  where
  jNP : j ∈ NP
  jNP = sub (here refl)
  c″ : Row 16
  c″ i = c′ i +₁₆ (c′ j *₁₆ R j i)
  ker″ : Kernel S c″
  ker″ = KL.L+ S {c′} {λ i → c′ j *₁₆ R j i} ker (KL.L* S (c′ j) {R j} (kerR j jNP))
  e″ : c″ zero ≡ k0
  e″ = trans (cong (_+₁₆ (c′ j *₁₆ R j zero)) e)
         (trans (cong (k0 +₁₆_) (trans (cong (c′ j *₁₆_) (R0 j jNP)) (zeroʳ (c′ j)))) (+-identityˡ k0))
  at-j : ∀ {l} → l ≡ j → c″ l ≡ k0
  at-j {l} refl = trans (cong (c′ l +₁₆_) (trans (cong (c′ l *₁₆_) (R-self l)) (*-identityʳ (c′ l)))) (char2 (c′ l))
  far : ∀ {l} → c′ l ≡ k0 → l ≡ j ⊎ R j l ≡ k0 → c″ l ≡ k0
  far {l} z (inj₁ p) = at-j p
  far {l} z (inj₂ zr) = trans (cong₂ _+₁₆_ z (trans (cong (c′ j *₁₆_) zr) (zeroʳ (c′ j)))) (+-identityˡ k0)
  cl″ : ∀ {l} → l ∈ j ∷ L → c″ l ≡ k0
  cl″ (here p) = at-j p
  cl″ {l} (there m) = far (cl m) (Rfar j jNP l (sub (there m)))
  back″ : W c″ → W c
  back″ w = back (C.resp {c = λ i → c″ i +₁₆ (c′ j *₁₆ R j i)} {d = c′} (λ i → cancel (c′ i) (c′ j *₁₆ R j i))
    (C.add {c = c″} {d = λ i → c′ j *₁₆ R j i} w (C.scale (c′ j) {R j} (R∈W j jNP))))

peel : ∀ (L : List (Fin 16)) → (∀ {l} → l ∈ L → l ∈ NP) → ∀ {c} → K1 c →
  ∃ λ c′ → K1 c′ × (∀ {l} → l ∈ L → c′ l ≡ k0) × (W c′ → W c)
peel [] sub {c} k = c , k , (λ ()) , (λ w → w)
peel (j ∷ L) sub k = step j L sub k (peel L (λ m → sub (there m)) k)

-- a relation of S, vanishing at x and at the non-powers of 2, is zero
vanish : ∀ {c} → K1 c → (∀ {l} → l ∈ NP → c l ≡ k0) → ∀ i → c i ≡ k0
vanish {c} (ker , e) cl i = go (cover i)
  where
  go : i ∈ NP ⊎ (i ≡ zero ⊎ ∃ λ r → i ≡ pr r) → c i ≡ k0
  go (inj₁ m) = cl m
  go (inj₂ (inj₁ refl)) = e
  go (inj₂ (inj₂ (r , refl))) =
    trans (sym (*-identityˡ (c (pr r)))) (trans (cong (_*₁₆ c (pr r)) (sym (pow-pivot r)))
      (trans (sym (dot-only (S r) c (pr r) (prem r))) (ker r)))
    where
    prem : ∀ r i′ → i′ ≢ pr r → S r i′ * c i′ ≡ k0
    prem r i′ ne = side (cover i′)
      where
      side : i′ ∈ NP ⊎ (i′ ≡ zero ⊎ ∃ λ r′ → i′ ≡ pr r′) → S r i′ * c i′ ≡ k0
      side (inj₁ m) = trans (cong (S r i′ *₁₆_) (cl m)) (zeroʳ (S r i′))
      side (inj₂ (inj₁ refl)) = trans (cong (S r zero *₁₆_) e) (zeroʳ (S r zero))
      side (inj₂ (inj₂ (r′ , refl))) = pwz (pow-facts r r′)
        where
        pwz : r′ ≡ r ⊎ S r (pr r′) ≡ k0 → S r (pr r′) * c (pr r′) ≡ k0
        pwz (inj₁ refl) = ⊥-elim (ne refl)
        pwz (inj₂ z) = trans (cong (_*₁₆ c (pr r′)) z) (zeroˡ (c (pr r′)))

W-final : ∀ {c} → (∃ λ c′ → K1 c′ × (∀ {l} → l ∈ NP → c′ l ≡ k0) × (W c′ → W c)) → W c
W-final (c′ , k′ , cl , back) = back (C.resp {c = λ _ → k0} {d = c′} (λ i → sym (vanish k′ cl i)) C.nil)

K1⊆W : ∀ {c} → K1 c → W c
K1⊆W k1c = W-final (peel NP (λ m → m) k1c)

W-is-K1 : ∀ c → (W c → K1 c) × (K1 c → W c)
W-is-K1 c = W⊆K1 , K1⊆W

------------------------------------------------------------------------
-- dimensions

-- W ≅ ker B (restriction to the binary coordinates) has dimension 11
dim-W : Solve.nullity B ≡ 11
dim-W = nullity-B

-- the quotient 𝔽₁₆¹⁶ / W has dimension 5 ...
quotient-dimension : 16 ∸ Solve.nullity B ≡ 5
quotient-dimension = cong (16 ∸_) nullity-B

-- ... although S has rank 4
rank-S : 16 ∸ Solve.nullity S ≡ 4
rank-S = cong (16 ∸_) nullity-S
