{-# OPTIONS --safe --without-K #-}
-- Semilinear maps of finite free modules, and their matrix representation.
--
-- A map F : Rⁿ → Rᵐ is σ-semilinear when
--   F(x + y) = F x + F y   and   F(a ·ᵥ x) = σ a ·ᵥ F x.
-- Results:
--   * every matrix A gives the σ-semilinear map x ↦ A·σ(x)      (`matrix-semi`);
--   * conversely a σ-semilinear F equals that map for the matrix
--     of its values on the standard basis, when σ is a ring endomorphism
--     (`represent`), and that matrix is unique                  (`rep-act`);
--   * identity is id-semilinear and σ-semilinear after τ-semilinear is
--     (σ ∘ τ)-semilinear                              (`id-semi`, `∘-semi`);
--   * in matrices, composition multiplies with a twist:
--     act σ A ∘ act τ B = act (σ ∘ τ) (A · σ(B))                (`act-∘`).
-- Twists multiply under composition, so semilinear maps with varying σ do
-- not form a category; they form a category graded by the monoid of
-- endomorphisms of R.
-- Reference: N. Bourbaki, Algebra I, Ch. II, §1.13 (semilinear maps and
--   their matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Semilinear.Map {c ℓ} (R : CommutativeRing c ℓ) where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕ
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open CommutativeRing R
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Group +-group using () renaming (∙-cancelʳ to +-cancelʳ)
open import Matrix.Base semiring using (Matrix; I; sum; sum-cong-≋; delta-right; *-distribˡ-sum; *-distribʳ-sum; ∑-comm)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)

private
  variable m n k : ℕ

-- Vectors and their operations.
Vec′ : ℕ → Set c
Vec′ n = Fin n → Carrier

infix 4 _≈ᵥ_
_≈ᵥ_ : Vec′ n → Vec′ n → Set ℓ
x ≈ᵥ y = ∀ i → x i ≈ y i

infixl 6 _+ᵥ_
_+ᵥ_ : Vec′ n → Vec′ n → Vec′ n
(x +ᵥ y) i = x i + y i

infixl 7 _·ᵥ_
_·ᵥ_ : Carrier → Vec′ n → Vec′ n
(a ·ᵥ x) i = a * x i

-- σ-semilinearity.
record Semilinear (σ : Carrier → Carrier) (F : Vec′ n → Vec′ m) : Set (c ⊔ ℓ) where
  field
    cong′ : ∀ {x y} → x ≈ᵥ y → F x ≈ᵥ F y
    hom-+ : ∀ x y → F (x +ᵥ y) ≈ᵥ F x +ᵥ F y
    hom-· : ∀ a x → F (a ·ᵥ x) ≈ᵥ σ a ·ᵥ F x

open Semilinear public

-- The map of a matrix: (A ⊙ x) i = Σⱼ A i j · σ (x j).
module _ (σ : Carrier → Carrier) where

  act : Matrix m n → Vec′ n → Vec′ m
  act A x i = sum (λ j → A i j * σ (x j))

module _ {σ : Carrier → Carrier}
  (hom : IsRingHomomorphism rawRing rawRing σ) where

  open IsRingHomomorphism hom using (+-homo; *-homo; 1#-homo; 0#-homo) renaming (⟦⟧-cong to σ-cong)

  matrix-semi : (A : Matrix m n) → Semilinear σ (act σ A)
  matrix-semi A = record
    { cong′ = λ e i → sum-cong-≋ λ j → *-congˡ (σ-cong (e j))
    ; hom-+ = λ x y i → trans (sum-cong-≋ (λ j → trans (*-congˡ (+-homo (x j) (y j))) (distribˡ (A i j) (σ (x j)) (σ (y j)))))
                              (∑-distrib-+ (λ j → A i j * σ (x j)) (λ j → A i j * σ (y j)))
    ; hom-· = λ a x i → trans (sum-cong-≋ (λ j → trans (*-congˡ (*-homo a (x j)))
                                 (trans (sym (*-assoc (A i j) (σ a) (σ (x j))))
                                   (trans (*-congʳ (*-comm (A i j) (σ a))) (*-assoc (σ a) (A i j) (σ (x j)))))))
                              (sym (*-distribˡ-sum (σ a) (λ j → A i j * σ (x j))))
    }

  -- The matrix of F: its columns are the values on the standard basis.
  rep : (Vec′ n → Vec′ m) → Matrix m n
  rep F i j = F (I j) i

  -- Every σ-semilinear map is the map of its matrix.
  -- A semilinear map sends 0 to 0.
  semi-zero : (F : Vec′ n → Vec′ m) → Semilinear σ F → F (λ _ → 0#) ≈ᵥ λ _ → 0#
  semi-zero F S i = +-cancelʳ (F (λ _ → 0#) i) (F (λ _ → 0#) i) 0#
    (trans (sym (hom-+ S (λ _ → 0#) (λ _ → 0#) i))
      (trans (cong′ S (λ _ → +-identityʳ 0#) i) (sym (+-identityˡ _))))

  -- F of a combination of basis vectors expands by semilinearity.
  expand : (F : Vec′ n → Vec′ m) → Semilinear σ F → (x : Vec′ n) →
    ∀ t (g : Fin t → Fin n) →
    F (λ j → sum {t} (λ l → I (g l) j * x (g l))) ≈ᵥ λ i → sum {t} (λ l → σ (x (g l)) * F (I (g l)) i)
  expand F S x ℕ.zero g = semi-zero F S
  expand F S x (ℕ.suc t) g i = begin
    F (λ j → I (g Fin.zero) j * x (g Fin.zero) + sum {t} (λ l → I (g (Fin.suc l)) j * x (g (Fin.suc l)))) i
      ≈⟨ cong′ S (λ j → +-congʳ (*-comm (I (g Fin.zero) j) (x (g Fin.zero)))) i ⟩
    F (x (g Fin.zero) ·ᵥ I (g Fin.zero) +ᵥ (λ j → sum {t} (λ l → I (g (Fin.suc l)) j * x (g (Fin.suc l))))) i
      ≈⟨ hom-+ S _ _ i ⟩
    F (x (g Fin.zero) ·ᵥ I (g Fin.zero)) i + F (λ j → sum {t} (λ l → I (g (Fin.suc l)) j * x (g (Fin.suc l)))) i
      ≈⟨ +-cong (hom-· S (x (g Fin.zero)) (I (g Fin.zero)) i) (expand F S x t (λ l → g (Fin.suc l)) i) ⟩
    σ (x (g Fin.zero)) * F (I (g Fin.zero)) i + sum {t} (λ l → σ (x (g (Fin.suc l))) * F (I (g (Fin.suc l))) i)
      ∎

  represent : (F : Vec′ n → Vec′ m) → Semilinear σ F → ∀ x → F x ≈ᵥ act σ (rep F) x
  represent {n = n} F S x i = begin
    F x i
      ≈⟨ cong′ S (λ j → sym (trans (sum-cong-≋ (λ l → *-comm (I l j) (x l))) (delta-right j x))) i ⟩
    F (λ j → sum (λ l → I l j * x l)) i
      ≈⟨ expand F S x n (λ l → l) i ⟩
    sum (λ l → σ (x l) * F (I l) i)
      ≈⟨ sum-cong-≋ (λ l → *-comm (σ (x l)) (F (I l) i)) ⟩
    sum (λ l → rep F i l * σ (x l))
      ∎

------------------------------------------------------------------------
-- Composition and identity.

id-semi : Semilinear (λ a → a) (λ (x : Vec′ n) → x)
id-semi = record { cong′ = λ e → e ; hom-+ = λ _ _ _ → refl ; hom-· = λ _ _ _ → refl }

∘-semi : ∀ {σ τ : Carrier → Carrier} {F : Vec′ n → Vec′ k} {G : Vec′ k → Vec′ m} →
  Semilinear σ G → Semilinear τ F → Semilinear (λ a → σ (τ a)) (λ x → G (F x))
∘-semi {G = G} SG SF = record
  { cong′ = λ e → cong′ SG (cong′ SF e)
  ; hom-+ = λ x y → λ i → trans (cong′ SG (hom-+ SF x y) i) (hom-+ SG _ _ i)
  ; hom-· = λ a x → λ i → trans (cong′ SG (hom-· SF a x) i) (hom-· SG _ _ i)
  }

-- The matrix of the map of A is A again, so the representation of
-- `represent` is the only one.
rep-act : ∀ {σ : Carrier → Carrier} (hom : IsRingHomomorphism rawRing rawRing σ)
  (A : Matrix m n) → ∀ i j → rep hom (act σ A) i j ≈ A i j
rep-act {σ = σ} hom A i j = trans (sum-cong-≋ (λ l → *-congˡ (lemma j l))) (delta-right j (A i))
  where
  open IsRingHomomorphism hom using (1#-homo; 0#-homo)
  -- σ fixes the entries of the identity matrix, which is symmetric.
  lemma : ∀ {d} (j l : Fin d) → σ (I j l) ≈ I l j
  lemma Fin.zero Fin.zero = 1#-homo
  lemma Fin.zero (Fin.suc l) = 0#-homo
  lemma (Fin.suc j) Fin.zero = 0#-homo
  lemma (Fin.suc j) (Fin.suc l) = lemma j l

-- Composition in matrix form: the twists multiply and the second matrix
-- is twisted by the first map's σ.
act-∘ : ∀ {σ τ : Carrier → Carrier} → IsRingHomomorphism rawRing rawRing σ →
  (A : Matrix m k) (B : Matrix k n) (x : Vec′ n) →
  act σ A (act τ B x) ≈ᵥ act (λ a → σ (τ a)) (λ i j → sum (λ l → A i l * σ (B l j))) x
act-∘ {σ = σ} {τ} hom A B x i = begin
  sum (λ l → A i l * σ (sum (λ j → B l j * τ (x j))))
    ≈⟨ sum-cong-≋ (λ l → *-congˡ (trans (sum-hom (λ j → B l j * τ (x j))) (sum-cong-≋ λ j → *-homo (B l j) (τ (x j))))) ⟩
  sum (λ l → A i l * sum (λ j → σ (B l j) * σ (τ (x j))))
    ≈⟨ sum-cong-≋ (λ l → *-distribˡ-sum (A i l) (λ j → σ (B l j) * σ (τ (x j)))) ⟩
  sum (λ l → sum (λ j → A i l * (σ (B l j) * σ (τ (x j)))))
    ≈⟨ ∑-comm (λ l j → A i l * (σ (B l j) * σ (τ (x j)))) ⟩
  sum (λ j → sum (λ l → A i l * (σ (B l j) * σ (τ (x j)))))
    ≈⟨ sum-cong-≋ (λ j → trans (sum-cong-≋ λ l → sym (*-assoc (A i l) (σ (B l j)) (σ (τ (x j)))))
         (sym (*-distribʳ-sum (σ (τ (x j))) (λ l → A i l * σ (B l j))))) ⟩
  sum (λ j → sum (λ l → A i l * σ (B l j)) * σ (τ (x j)))
    ∎
  where open IsRingHomomorphism hom using (*-homo)
        open import Matrix.Determinant.Hom R R _ hom using (sum-hom)
