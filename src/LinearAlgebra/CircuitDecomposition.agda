{-# OPTIONS --safe --without-K #-}
-- Circuit decomposition of a coefficient subspace (local rank preservation).
--
-- Let L ⊆ F^n be a subspace of coefficient vectors over a discrete field F, for instance the
-- relations Σ cᵢ wᵢ = 0 among a finite family (wᵢ).  A circuit of L is a nonzero c ∈ L whose
-- support is minimal: every d ∈ L with supp d ⊆ supp c missing a point of supp c is zero.
-- The rank of a circuit is its support size minus one.
--
-- `decompose`: every c ∈ L with at most k+1 nonzero entries is a linear combination of circuits
-- of L with at most k+1 nonzero entries each (each supported inside supp c).
-- Hence the quotient F^n / W_{≤k} by the span W_{≤k} of circuits of rank ≤ k satisfies
-- c ∈ L ⇔ c ∈ W_{≤k} on every c of support ≤ k+1 (`local-kernel`): the family (π eᵢ)
-- has the same relations as (wᵢ) on every sub-family of size ≤ k+1, so the same ranks.
--
-- Proof (elimination on supports, no rank-nullity): if c ∈ L is not a circuit, some nonzero d ∈ L
-- has supp d ⊊ supp c.  Pick j with dⱼ ≠ 0 and put c′ = c − (cⱼ/dⱼ) d.  Then
-- supp c′ ⊊ supp c, and c = c′ + (cⱼ/dⱼ) d with both c′, d of smaller support.
--
-- Hypothesis `smaller?`: it is decidable whether a given c ∈ L has a nonzero d ∈ L with strictly
-- smaller support.  For L = kernel of a matrix over a field this is finite elimination
-- over the supports supp c ∖ {i}.
-- For a matroid representation over a field the circuits of the family span the relation space
-- (Oxley, Matroid Theory, 2nd ed., Section 1.1 and 6.1); the support bound and the constructive
-- elimination are what is used here.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; _+_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
module LinearAlgebra.CircuitDecomposition {F : Set}
  {_⊕_ _⊗_ : F → F → F} {⊖_ : F → F} {𝟘 𝟙 : F}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : Decidable {A = F} _≡_)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  {n : ℕ} (L : (Fin n → F) → Set)
  (L0 : L (λ _ → 𝟘))
  (L+ : ∀ {c d} → L c → L d → L (λ i → c i ⊕ d i))
  (L* : ∀ a {c} → L c → L (λ i → a ⊗ c i))
  (Lresp : ∀ {c d} → (∀ i → c i ≡ d i) → L c → L d) where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Induction using (<-rec)
open import Data.Nat.Properties using (+-mono-≤; +-mono-<-≤; +-mono-≤-<; ≤-trans; <⇒≤; ≤-refl)
open import Data.Fin.Properties using (all?; ¬∀⇒∃¬)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-assoc; *-comm; *-identityʳ; *-identityˡ; zeroʳ; zeroˡ; +-identityˡ; +-identityʳ; +-assoc; -‿inverseʳ; distribʳ)
  renaming (_+_ to _+′_; _*_ to _*′_; 0# to 0′; -_ to -′_)

Vec : Set
Vec = Fin n → F

Zero : Vec → Set
Zero c = ∀ i → c i ≡ 𝟘

-- supp d ⊆ supp c
SuppIn : Vec → Vec → Set
SuppIn d c = ∀ i → c i ≡ 𝟘 → d i ≡ 𝟘

-- nonzero relation with support strictly inside that of c
Smaller : Vec → Set
Smaller c = ∃ λ d → L d × ¬ Zero d × SuppIn d c × (∃ λ i → c i ≢ 𝟘 × d i ≡ 𝟘)

Circuit : Vec → Set
Circuit c = L c × ¬ Zero c × (∀ d → L d → SuppIn d c → (∃ λ i → c i ≢ 𝟘 × d i ≡ 𝟘) → Zero d)

module _ (smaller? : ∀ c → L c → Dec (Smaller c)) where

  ind : F → ℕ
  ind x = if does (x ≟ 𝟘) then 0 else 1

  nnz : ∀ {m} → (Fin m → F) → ℕ
  nnz {zero} c = 0
  nnz {suc m} c = ind (c zero) + nnz (λ i → c (suc i))

  ind-≤ : ∀ {x y} → (x ≡ 𝟘 → y ≡ 𝟘) → ind y ≤ ind x
  ind-≤ {x} {y} f with x ≟ 𝟘 | y ≟ 𝟘
  ... | yes p | yes q = z≤n
  ... | yes p | no q = ⊥-elim (q (f p))
  ... | no p | yes q = z≤n
  ... | no p | no q = s≤s z≤n

  ind-< : ∀ {x y} → x ≢ 𝟘 → y ≡ 𝟘 → ind y < ind x
  ind-< {x} {y} nx ey with x ≟ 𝟘 | y ≟ 𝟘
  ... | yes p | _ = ⊥-elim (nx p)
  ... | no p | yes q = s≤s z≤n
  ... | no p | no q = ⊥-elim (q ey)

  nnz-mono : ∀ {m} {c d : Fin m → F} → (∀ i → c i ≡ 𝟘 → d i ≡ 𝟘) → nnz d ≤ nnz c
  nnz-mono {zero} s = z≤n
  nnz-mono {suc m} s = +-mono-≤ (ind-≤ (s zero)) (nnz-mono (λ i → s (suc i)))

  nnz-strict : ∀ {m} {c d : Fin m → F} → (∀ i → c i ≡ 𝟘 → d i ≡ 𝟘) → ∀ j → c j ≢ 𝟘 → d j ≡ 𝟘 → nnz d < nnz c
  nnz-strict s zero cj dj = +-mono-<-≤ (ind-< cj dj) (nnz-mono (λ i → s (suc i)))
  nnz-strict s (suc j) cj dj = +-mono-≤-< (ind-≤ (s zero)) (nnz-strict (λ i → s (suc i)) j cj dj)

  ind-zero : ∀ {x} → x ≡ 𝟘 → ind x ≡ 0
  ind-zero {x} e with x ≟ 𝟘
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne e)

  ind-nz : ∀ {x} → x ≢ 𝟘 → ind x ≡ 1
  ind-nz {x} ne with x ≟ 𝟘
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  -- the nonzero entries of a vector with at most k of them lie among k positions
  cover : ∀ {n} (f : Fin n → F) k → nnz f ≤ k →
    ∃ λ (xs : List (Fin n)) → length xs ≤ k × (∀ i → f i ≢ 𝟘 → i ∈ xs)
  cover {zero} f k le = [] , z≤n , λ ()
  cover {suc n} f k le = go (f zero ≟ 𝟘)
    where
    tl : Fin n → F
    tl i = f (suc i)
    go : Dec (f zero ≡ 𝟘) → ∃ λ (xs : List (Fin (suc n))) → length xs ≤ k × (∀ i → f i ≢ 𝟘 → i ∈ xs)
    go (yes e) with cover tl k (subst (λ t → t + nnz tl ≤ k) (ind-zero e) le)
    ... | xs , len , cov = map suc xs , subst (_≤ k) (sym (length-map suc xs)) len , λ
          { zero ne → ⊥-elim (ne e)
          ; (suc j) ne → ∈-map⁺ suc (cov j ne) }
    go (no ne) = go′ k (subst (λ t → t + nnz tl ≤ k) (ind-nz ne) le)
      where
      go′ : ∀ k → suc (nnz tl) ≤ k → ∃ λ (xs : List (Fin (suc n))) → length xs ≤ k × (∀ i → f i ≢ 𝟘 → i ∈ xs)
      go′ (suc k′) (s≤s le′) with cover tl k′ le′
      ... | xs , len , cov = zero ∷ map suc xs , s≤s (subst (_≤ k′) (sym (length-map suc xs)) len) , λ
            { zero _ → here refl
            ; (suc j) nj → there (∈-map⁺ suc (cov j nj)) }

  -- spans of a family R of generators
  data Span (R : Vec → Set) : Vec → Set where
    nil : Span R (λ _ → 𝟘)
    gen : ∀ {c} → R c → Span R c
    add : ∀ {c d} → Span R c → Span R d → Span R (λ i → c i ⊕ d i)
    scale : ∀ a {c} → Span R c → Span R (λ i → a ⊗ c i)
    resp : ∀ {c d} → (∀ i → c i ≡ d i) → Span R c → Span R d

  Span-map : ∀ {R R′ : Vec → Set} → (∀ {c} → R c → R′ c) → ∀ {c} → Span R c → Span R′ c
  Span-map f nil = nil
  Span-map f (gen r) = gen (f r)
  Span-map f (add s t) = add (Span-map f s) (Span-map f t)
  Span-map f (scale a s) = scale a (Span-map f s)
  Span-map f (resp e s) = resp e (Span-map f s)

  Span⊆L : ∀ {R : Vec → Set} → (∀ {c} → R c → L c) → ∀ {c} → Span R c → L c
  Span⊆L f nil = L0
  Span⊆L f (gen r) = f r
  Span⊆L f (add s t) = L+ (Span⊆L f s) (Span⊆L f t)
  Span⊆L f (scale a s) = L* a (Span⊆L f s)
  Span⊆L f (resp e s) = Lresp e (Span⊆L f s)

  -- circuits of support size ≤ N, i.e. of rank ≤ N - 1
  Circ≤ : ℕ → Vec → Set
  Circ≤ N d = Circuit d × nnz d ≤ N

  -- the span W_{≤k} of circuits of rank ≤ k
  W : ℕ → Vec → Set
  W k = Span (Circ≤ (suc k))

  zero? : ∀ c → Dec (Zero c)
  zero? c = all? (λ i → c i ≟ 𝟘)

  nonzero-index : ∀ d → ¬ Zero d → ∃ λ j → d j ≢ 𝟘
  nonzero-index d nz = ¬∀⇒∃¬ n (λ i → d i ≡ 𝟘) (λ i → d i ≟ 𝟘) nz

  -- elimination coefficient e = -(cⱼ/dⱼ): cⱼ + e dⱼ = 0
  pivot : ∀ {cj dj} → dj ≢ 𝟘 → ∃ λ e → cj ⊕ (e ⊗ dj) ≡ 𝟘
  pivot {cj} {dj} nd with inverse dj nd
  ... | y , dy = (⊖ cj) ⊗ y , trans (cong (cj ⊕_) e-dj) (-‿inverseʳ cj)
    where
    e-dj : ((⊖ cj) ⊗ y) ⊗ dj ≡ ⊖ cj
    e-dj = trans (*-assoc (⊖ cj) y dj)
           (trans (cong ((⊖ cj) ⊗_) (trans (*-comm y dj) dy)) (*-identityʳ (⊖ cj)))

  recon : ∀ e x z → (x ⊕ (e ⊗ z)) ⊕ ((⊖ e) ⊗ z) ≡ x
  recon e x z = trans (+-assoc x (e ⊗ z) ((⊖ e) ⊗ z))
    (trans (cong (x ⊕_) (trans (sym (distribʳ z e (⊖ e))) (trans (cong (_⊗ z) (-‿inverseʳ e)) (zeroˡ z))))
           (+-identityʳ x))

  step : ∀ N → (∀ {M} → M < N → ∀ c → nnz c ≡ M → L c → Span (Circ≤ M) c) →
    ∀ c → nnz c ≡ N → L c → Span (Circ≤ N) c
  step N ih c e Lc with zero? c
  ... | yes z = resp (λ i → sym (z i)) nil
  ... | no nz = case N ih c e Lc nz (smaller? c Lc)
    where
    case : ∀ N → (∀ {M} → M < N → ∀ c → nnz c ≡ M → L c → Span (Circ≤ M) c) →
      ∀ c → nnz c ≡ N → L c → ¬ Zero c → Dec (Smaller c) → Span (Circ≤ N) c
    case N ih c refl Lc nz (no ns) = gen ((Lc , nz , minimal) , ≤-refl)
      where
      minimal : ∀ d → L d → SuppIn d c → (∃ λ i → c i ≢ 𝟘 × d i ≡ 𝟘) → Zero d
      minimal d Ld sub w with zero? d
      ... | yes z = z
      ... | no nzd = ⊥-elim (ns (d , Ld , nzd , sub , w))
    case N ih c refl Lc nz (yes (d , Ld , nzd , sub , i , ci , di)) =
      resp (λ k → recon e₀ (c k) (d k)) (add (Span-map (up (<⇒≤ lt′)) S′) (scale (⊖ e₀) (Span-map (up (<⇒≤ ltd)) Sd)))
      where
      j = proj₁ (nonzero-index d nzd)
      dj = proj₂ (nonzero-index d nzd)
      cj : c j ≢ 𝟘
      cj c0 = dj (sub j c0)
      e₀ = proj₁ (pivot {c j} dj)
      c′ : Vec
      c′ k = c k ⊕ (e₀ ⊗ d k)
      L′ : L c′
      L′ = L+ Lc (L* e₀ Ld)
      sub′ : SuppIn c′ c
      sub′ k ck = trans (cong₂ _⊕_ ck (trans (cong (e₀ ⊗_) (sub k ck)) (zeroʳ e₀))) (+-identityʳ 𝟘)
      c′j : c′ j ≡ 𝟘
      c′j = proj₂ (pivot {c j} dj)
      lt′ : nnz c′ < nnz c
      lt′ = nnz-strict sub′ j cj c′j
      ltd : nnz d < nnz c
      ltd = nnz-strict sub i ci di
      S′ : Span (Circ≤ (nnz c′)) c′
      S′ = ih lt′ c′ refl L′
      Sd : Span (Circ≤ (nnz d)) d
      Sd = ih ltd d refl Ld
      up : ∀ {M} → M ≤ nnz c → ∀ {x} → Circ≤ M x → Circ≤ (nnz c) x
      up le (cir , b) = cir , ≤-trans b le

  -- circuit decomposition: c ∈ L is a combination of circuits of support ≤ nnz c
  decompose : ∀ c → L c → Span (Circ≤ (nnz c)) c
  decompose c Lc = <-rec (λ N → ∀ c → nnz c ≡ N → L c → Span (Circ≤ N) c) step (nnz c) c refl Lc

  decompose-local : ∀ {k c} → nnz c ≤ suc k → L c → W k c
  decompose-local {k} {c} le Lc = Span-map (λ { (cir , b) → cir , ≤-trans b le }) (decompose c Lc)

  W⊆L : ∀ k {c} → W k c → L c
  W⊆L k = Span⊆L (λ r → proj₁ (proj₁ r))

  -- local kernel equality: on supports of size ≤ k+1, relations of S and of the quotient by W_{≤k} agree
  local-kernel : ∀ {k c} → nnz c ≤ suc k → (L c → W k c) × (W k c → L c)
  local-kernel le = decompose-local le , W⊆L _
