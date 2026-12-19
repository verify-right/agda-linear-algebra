{-# OPTIONS --safe --without-K #-}
-- Splitting certificates for short exact sequences of finitely presented
-- modules (Freyd presentations, `Freyd.Presentation`).
--
-- A sequence A —i→ B —p→ C with a section s : C → B (p∘s = id) that is exact
-- at B (every map killed by p factors through i) and has i monic splits: there
-- is a retraction r : B → A with r∘i = id and i∘r + s∘p = id, hence
-- B ≅ A ⊕ C. The retraction comes from factoring the map id − s∘p through i,
-- which is possible because p kills it: p∘(id − s∘p) = p − (p∘s)∘p = 0.
-- Composition is `g ∘ f` = "g after f", as in `Freyd.Presentation`; equality is
-- modulo relations (`≈P`).
-- Reference: S. Mac Lane, Categories for the Working Mathematician, Ch. VIII,
--   §3 (split short exact sequences); Freyd presentations as in
--   Posur, Appl. Categ. Struct. 29 (2021).
open import Algebra.Bundles using (CommutativeRing; Ring)
import Level
module Freyd.SplitExact {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; semiring; refl; sym; trans; +-cong; +-identityʳ; +-comm; zeroʳ)
open import Matrix.Base semiring using (Matrix; sum; sum-zero; sum-cong-≋; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc)
open import Freyd.Presentation semiring
  using (Obj; Map; map; _∘_; _≈P_; equal; _⊞_; ⊞-cong; ⊞-assoc; ⊞-comm; ·-distribʳ-⊞; ·-distribˡ-⊞
        ; ≈P-refl; ≈P-sym; ≈P-trans; ∘-congˡ; ∘-congʳ; ≋⇒≈P; idM; ∘-identityˡ; ∘-identityʳ; ∘-assoc)
open import Freyd.Cokernel semiring using (zeroMap)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Algebra.Properties.Group (Ring.+-group (CommutativeRing.ring R)) using (inverseˡ-unique; ε⁻¹≈ε)
open import Algebra.Properties.AbelianGroup (CommutativeRing.+-abelianGroup R) using (⁻¹-∙-comm)
open Obj
open Map

-- Sum of parallel maps.
infixl 6 _⊕_
_⊕_ : ∀ {A B} → Map A B → Map A B → Map A B
_⊕_ {A} {B} f g = map (datum f ⊞ datum g) (witness f ⊞ witness g)
  (≋-trans (·-distribˡ-⊞ (ρ A) (datum f) (datum g))
  (≋-trans (⊞-cong (respects f) (respects g)) (≋-sym (·-distribʳ-⊞ (witness f) (witness g) (ρ B)))))

private
  zero-row : ∀ {m k n} (A : Matrix m k) → (A · (λ (_ : Fin k) (_ : Fin n) → 0#)) ≋ (λ _ _ → 0#)
  zero-row {k = k} A i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  neg-left : ∀ {m n} (A : Matrix m n) → (negM A ⊞ A) ≋ (λ _ _ → 0#)
  neg-left A i j = trans (+-comm _ _) (⊞-neg A i j)

  -- (−A)·B = −(A·B) and A·(−B) = −(A·B).
  neg-·ˡ : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (negM A · B) ≋ negM (A · B)
  neg-·ˡ A B i j = inverseˡ-unique _ _ (trans (sym (·-distribʳ-⊞ (negM A) A B i j))
    (trans (sum-cong-≋ (λ l → CommutativeRing.*-cong R (neg-left A i l) refl)) (zero-· B i j)))

  neg-·ʳ : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (A · negM B) ≋ negM (A · B)
  neg-·ʳ A B i j = inverseˡ-unique _ _ (trans (sym (·-distribˡ-⊞ A (negM B) B i j))
    (trans (sum-cong-≋ (λ l → CommutativeRing.*-cong R refl (neg-left B l j))) (zero-row A i j)))

-- Public forms of the negation laws for matrix products.
negM-·ˡ : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (negM A · B) ≋ negM (A · B)
negM-·ˡ = neg-·ˡ

negM-·ʳ : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → (A · negM B) ≋ negM (A · B)
negM-·ʳ = neg-·ʳ

-- Negation of a map.
neg : ∀ {A B} → Map A B → Map A B
neg {A} {B} f = map (negM (datum f)) (negM (witness f))
  (≋-trans (neg-·ʳ (ρ A) (datum f)) (≋-trans (λ i j → CommutativeRing.-‿cong R (respects f i j)) (≋-sym (neg-·ˡ (witness f) (ρ B)))))

------------------------------------------------------------------------
-- Additive laws modulo relations.

⊕-cong : ∀ {A B} {f f′ g g′ : Map A B} → f ≈P f′ → g ≈P g′ → (f ⊕ g) ≈P (f′ ⊕ g′)
⊕-cong {A} {B} {f} {f′} {g} {g′} (equal h h′ e) (equal l l′ e′) = equal (h ⊞ l) (h′ ⊞ l′) eq
  where
  eq : ((datum f ⊞ datum g) ⊞ ((h ⊞ l) · ρ B)) ≋ ((datum f′ ⊞ datum g′) ⊞ ((h′ ⊞ l′) · ρ B))
  eq i j = trans (CommutativeRing.+-cong R refl (·-distribʳ-⊞ h l (ρ B) i j))
    (trans (shuffle _ _ _ _)
    (trans (CommutativeRing.+-cong R (e i j) (e′ i j))
    (trans (sym (shuffle _ _ _ _)) (CommutativeRing.+-cong R refl (sym (·-distribʳ-⊞ h′ l′ (ρ B) i j))))))
    where
    shuffle : ∀ a b x y → (a + b) + (x + y) ≈ (a + x) + (b + y)
    shuffle a b x y = trans (CommutativeRing.+-assoc R a b (x + y))
      (trans (CommutativeRing.+-cong R refl (trans (sym (CommutativeRing.+-assoc R b x y)) (trans (CommutativeRing.+-cong R (+-comm b x) refl) (CommutativeRing.+-assoc R x b y))))
      (sym (CommutativeRing.+-assoc R a x (b + y))))

⊕-assoc : ∀ {A B} (f g k : Map A B) → ((f ⊕ g) ⊕ k) ≈P (f ⊕ (g ⊕ k))
⊕-assoc f g k = ≋⇒≈P (⊞-assoc (datum f) (datum g) (datum k))

⊕-comm : ∀ {A B} (f g : Map A B) → (f ⊕ g) ≈P (g ⊕ f)
⊕-comm f g = ≋⇒≈P (⊞-comm (datum f) (datum g))

⊕-zeroʳ : ∀ {A B} (f : Map A B) → (f ⊕ zeroMap A B) ≈P f
⊕-zeroʳ f = ≋⇒≈P (λ i j → +-identityʳ _)

⊕-neg : ∀ {A B} (f : Map A B) → (f ⊕ neg f) ≈P zeroMap A B
⊕-neg f = ≋⇒≈P (⊞-neg (datum f))

neg-cong : ∀ {A B} {f g : Map A B} → f ≈P g → neg f ≈P neg g
neg-cong {A} {B} {f} {g} (equal h h′ e) = equal (negM h) (negM h′) eq
  where
  eq : (negM (datum f) ⊞ (negM h · ρ B)) ≋ (negM (datum g) ⊞ (negM h′ · ρ B))
  eq i j = trans (CommutativeRing.+-cong R refl (neg-·ˡ h (ρ B) i j))
    (trans (sym (negadd _ _)) (trans (CommutativeRing.-‿cong R (e i j)) (trans (negadd _ _)
      (CommutativeRing.+-cong R refl (sym (neg-·ˡ h′ (ρ B) i j))))))
    where
    negadd : ∀ a b → - (a + b) ≈ - a + - b
    negadd a b = sym (⁻¹-∙-comm a b)

-- Composition is bilinear modulo relations.
∘-⊕ʳ : ∀ {A B C} (k : Map B C) (f g : Map A B) → (k ∘ (f ⊕ g)) ≈P ((k ∘ f) ⊕ (k ∘ g))
∘-⊕ʳ k f g = ≋⇒≈P (·-distribʳ-⊞ (datum f) (datum g) (datum k))

∘-⊕ˡ : ∀ {A B C} (f g : Map B C) (e : Map A B) → ((f ⊕ g) ∘ e) ≈P ((f ∘ e) ⊕ (g ∘ e))
∘-⊕ˡ f g e = ≋⇒≈P (·-distribˡ-⊞ (datum e) (datum f) (datum g))

∘-negʳ : ∀ {A B C} (k : Map B C) (f : Map A B) → (k ∘ neg f) ≈P neg (k ∘ f)
∘-negʳ k f = ≋⇒≈P (neg-·ˡ (datum f) (datum k))

∘-negˡ : ∀ {A B C} (f : Map B C) (e : Map A B) → (neg f ∘ e) ≈P neg (f ∘ e)
∘-negˡ f e = ≋⇒≈P (neg-·ʳ (datum e) (datum f))

∘-zeroʳ : ∀ {A B C} (k : Map B C) → (k ∘ zeroMap A B) ≈P zeroMap A C
∘-zeroʳ k = ≋⇒≈P (zero-· (datum k))

neg-zero : ∀ {A B} → neg (zeroMap A B) ≈P zeroMap A B
neg-zero = ≋⇒≈P (λ i j → ε⁻¹≈ε)

------------------------------------------------------------------------
-- The split short exact sequence.

-- Exactness at B, i monic and a section: the data of a split sequence.
record Sequence (A B C : Obj) : Set (c Level.⊔ ℓ) where
  field
    i : Map A B
    p : Map B C
    s : Map C B
    p∘i : (p ∘ i) ≈P zeroMap A C
    p∘s : (p ∘ s) ≈P idM C
    exact : ∀ {X} (g : Map X B) → (p ∘ g) ≈P zeroMap X C → Σ (Map X A) λ r → g ≈P (i ∘ r)
    monic : ∀ {X} (u v : Map X A) → (i ∘ u) ≈P (i ∘ v) → u ≈P v

-- The certificate: a retraction r with r∘i = id and i∘r + s∘p = id.
record Splitting {A B C : Obj} (S : Sequence A B C) : Set (c Level.⊔ ℓ) where
  open Sequence S
  field
    r : Map B A
    retraction : (r ∘ i) ≈P idM A
    decomposition : ((i ∘ r) ⊕ (s ∘ p)) ≈P idM B

-- Every exact, monic, sectioned sequence splits.
split : ∀ {A B C} (S : Sequence A B C) → Splitting S
split {A} {B} {C} S = record { r = r ; retraction = retraction ; decomposition = decomposition }
  where
  open Sequence S
  -- e = id − s∘p
  e : Map B B
  e = idM B ⊕ neg (s ∘ p)

  p∘e : (p ∘ e) ≈P zeroMap B C
  p∘e = ≈P-trans (∘-⊕ʳ p (idM B) (neg (s ∘ p)))
    (≈P-trans (⊕-cong (∘-identityʳ p) (≈P-trans (∘-negʳ p (s ∘ p)) (neg-cong (≈P-trans (≈P-sym (∘-assoc p s p)) (≈P-trans (∘-congˡ p p∘s) (∘-identityˡ p))))))
      (⊕-neg p))

  fac = exact e p∘e
  r : Map B A
  r = proj₁ fac
  e≈ : e ≈P (i ∘ r)
  e≈ = proj₂ fac

  -- (i ∘ r) ∘ i = i
  i∘r∘i : (i ∘ (r ∘ i)) ≈P (i ∘ idM A)
  i∘r∘i = ≈P-trans (≈P-sym (∘-assoc i r i)) (≈P-trans (∘-congˡ i (≈P-sym e≈))
    (≈P-trans (∘-⊕ˡ (idM B) (neg (s ∘ p)) i)
    (≈P-trans (⊕-cong (∘-identityˡ i) (≈P-trans (∘-negˡ (s ∘ p) i)
       (neg-cong (≈P-trans (∘-assoc i p s) (≈P-trans (∘-congʳ s p∘i) (∘-zeroʳ s))))))
    (≈P-trans (⊕-cong ≈P-refl neg-zero) (≈P-trans (⊕-zeroʳ i) (≈P-sym (∘-identityʳ i)))))))

  retraction : (r ∘ i) ≈P idM A
  retraction = monic (r ∘ i) (idM A) i∘r∘i

  decomposition : ((i ∘ r) ⊕ (s ∘ p)) ≈P idM B
  decomposition = ≈P-trans (⊕-cong (≈P-sym e≈) ≈P-refl)
    (≈P-trans (⊕-assoc (idM B) (neg (s ∘ p)) (s ∘ p))
    (≈P-trans (⊕-cong ≈P-refl (≈P-trans (⊕-comm (neg (s ∘ p)) (s ∘ p)) (⊕-neg (s ∘ p))))
      (⊕-zeroʳ (idM B))))
