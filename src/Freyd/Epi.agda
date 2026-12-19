{-# OPTIONS --safe --without-K #-}
-- Epimorphisms of finitely presented modules, and the colift along one (Posur, "A constructive approach to Freyd
-- categories", arXiv:1712.03492v1, Lemma 3.7 and Construction 3.14).
--
-- `Split f` is the witness that f is surjective modulo relations: a section S and a relator T with
--     I = S·datum f + T·ρ Z                                                                        (`splits`).
-- It is data, not a proposition, exactly as the paper's epi hypothesis is (Remark A.7): the colift formula consumes S.
--
--   `split⇒epi`  a split epimorphism cancels on the right. The proof multiplies the hypothesis by S and repairs the
--                two sides with the respecting witnesses of g and h; no subtraction is used.
--   `π-split`    the cokernel projection is split (datum = identity), hence epi — the paper's Lemma 3.7.
--   `Colift`     given a split epi f : A → B and τ : A → X that annihilates everything f annihilates (`Kills`), the
--                colift u : B → X with u ∘ f ≈P τ. Datum S·datum τ; both the witness of u and the factorization come
--                from `Kills` applied to ρ B·S and to I − datum f·S, whose composites with datum f are relation
--                combinations by `splits`.
--
-- With `Freyd.Factor.factor` (lift along a mono, Construction 3.13) this completes the pair of abelian axioms (16) and
-- (17) of the paper's Appendix A for presentation categories over a commutative ring.
open import Algebra.Bundles using (CommutativeRing)
module Freyd.Epi {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; 0#; semiring; refl; sym; trans; +-cong; +-assoc; +-comm; +-identityʳ; +-identityˡ; -‿inverseˡ; -‿inverseʳ; -‿cong; -_; zeroˡ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ; sum; sum-cong-≋; sum-zero)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; equal; _⊞_; ⊞-cong; ⊞-assoc; ⊞-comm; ·-distribˡ-⊞; ·-distribʳ-⊞; ≋⇒≈P)
open import Freyd.Cokernel semiring using (coker; π; zeroMap)
open import Freyd.RelativeImage R using (Through)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.Kernel R using (neg-cancel; neg-cancelˡ)
open import Algebra.Properties.AbelianGroup (CommutativeRing.+-abelianGroup R) using (⁻¹-∙-comm)
open import Algebra.Properties.Group (CommutativeRing.+-group R) using (⁻¹-involutive)
import Level
open Obj
open Map

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  ⊞-zeroʳ : ∀ {m n} (A : Matrix m n) → (A ⊞ Zm) ≋ A
  ⊞-zeroʳ A i j = +-identityʳ _

  -- (a + b) + (c + d) = (a + c) + (b + d)
  shuffle : ∀ {m n} (A B C D : Matrix m n) → ((A ⊞ B) ⊞ (C ⊞ D)) ≋ ((A ⊞ C) ⊞ (B ⊞ D))
  shuffle A B C D i j = trans (+-assoc _ _ _) (trans (+-cong refl
    (trans (sym (+-assoc _ _ _)) (trans (+-cong (+-comm _ _) refl) (+-assoc _ _ _))))
    (sym (+-assoc _ _ _)))

  -- A·B − A·B cancels pointwise, used to turn a relation equation into a `Through` certificate.
  neg-sum : ∀ {m n} (A : Matrix m n) i j → (A i j + negM A i j) ≈ 0#
  neg-sum A i j = -‿inverseˡ′ where
    -‿inverseˡ′ : (A i j + negM A i j) ≈ 0#
    -‿inverseˡ′ = trans (+-comm _ _) (-‿inverseˡ _)

module _ {Y Z : Obj} (f : Map Y Z) where

  Epi : Set (c Level.⊔ ℓ)
  Epi = ∀ {W} (g h : Map Z W) → (g ∘ f) ≈P (h ∘ f) → g ≈P h

  record Split : Set (c Level.⊔ ℓ) where
    constructor split
    field
      section : Matrix (gen Z) (gen Y)
      relator : Matrix (gen Z) (rel Z)
      splits  : I ≋ ((section · datum f) ⊞ (relator · ρ Z))

  -- Every map out of Z is recovered from its composite with f, up to a relation combination.
  module _ (sp : Split) where
    open Split sp

    private
      recover : ∀ {W} (g : Map Z W) →
        datum g ≋ ((section · (datum f · datum g)) ⊞ ((relator · witness g) · ρ W))
      recover {W} g = ≋-trans (≋-sym (·-identityˡ (datum g)))
        (≋-trans (·-cong splits ≋-refl)
        (≋-trans (·-distribʳ-⊞ (section · datum f) (relator · ρ Z) (datum g))
        (≋-trans (⊞-cong (·-assoc section (datum f) (datum g)) (·-assoc relator (ρ Z) (datum g)))
          (⊞-cong ≋-refl (≋-trans (·-cong {A = relator} ≋-refl (respects g))
            (≋-sym (·-assoc relator (witness g) (ρ W))))))))

    split⇒epi : Epi
    split⇒epi {W} g h (equal L L′ e) = equal M M′ chain
      where
      F = datum f
      S = section
      T = relator
      M = (S · L) ⊞ (T · witness h)
      M′ = (S · L′) ⊞ (T · witness g)
      step : ∀ (k : Map Z W) (N : Matrix (gen Y) (rel W)) (c : Matrix (rel Z) (rel W)) →
        (datum k ⊞ (((S · N) ⊞ (T · c)) · ρ W)) ≋
        (((S · (F · datum k)) ⊞ ((S · N) · ρ W)) ⊞ (((T · witness k) · ρ W) ⊞ ((T · c) · ρ W)))
      step k N c = ≋-trans (⊞-cong (recover k) (·-distribʳ-⊞ (S · N) (T · c) (ρ W)))
        (shuffle (S · (F · datum k)) ((T · witness k) · ρ W) ((S · N) · ρ W) ((T · c) · ρ W))
      pull : ∀ (k : Map Z W) (N : Matrix (gen Y) (rel W)) →
        ((S · (F · datum k)) ⊞ ((S · N) · ρ W)) ≋ (S · ((F · datum k) ⊞ (N · ρ W)))
      pull k N = ≋-trans (⊞-cong ≋-refl (·-assoc S N (ρ W))) (≋-sym (·-distribˡ-⊞ S (F · datum k) (N · ρ W)))
      mid : ∀ (k : Map Z W) (c : Matrix (rel Z) (rel W)) → Matrix (gen Z) (gen W)
      mid k c = ((T · witness k) · ρ W) ⊞ ((T · c) · ρ W)
      chain : (datum g ⊞ (M · ρ W)) ≋ (datum h ⊞ (M′ · ρ W))
      chain = ≋-trans (step g L (witness h))
        (≋-trans (⊞-cong (pull g L) ≋-refl)
        (≋-trans (⊞-cong (·-cong {A = S} ≋-refl e) ≋-refl)
        (≋-trans (⊞-cong (≋-sym (pull h L′)) (λ i j → +-comm _ _))
                 (≋-sym (step h L′ (witness g))))))

-- Lemma 3.7: the cokernel projection has the identity datum, hence is split, hence an epimorphism.
π-split : ∀ {A B} (f : Map A B) → Split (π f)
π-split {A} {B} f = split I Zm
  (≋-sym (≋-trans (⊞-cong (·-identityˡ I) (zero-· (ρ (coker f)))) (⊞-zeroʳ I)))

π-epi : ∀ {A B} (f : Map A B) → Epi (π f)
π-epi f = split⇒epi (π f) (π-split f)

------------------------------------------------------------------------
-- Construction 3.14: colift along a split epimorphism.

private
  -- From p + q ≈ 0 infer q ≈ −p, and from i ≈ a + b infer a ≈ i + (−b).
  from-zero : ∀ {m n} (P Q : Matrix m n) → (P ⊞ Q) ≋ Zm → Q ≋ negM P
  from-zero P Q e i j = trans (sym (+-identityˡ _))
    (trans (+-cong (sym (-‿inverseˡ (P i j))) refl)
    (trans (+-assoc _ _ _) (trans (+-cong refl (e i j)) (+-identityʳ _))))

  move : ∀ {m n} (Ix A Bm : Matrix m n) → Ix ≋ (A ⊞ Bm) → A ≋ (Ix ⊞ negM Bm)
  move Ix A Bm e i j = trans (sym (+-identityʳ _))
    (trans (+-cong refl (sym (-‿inverseʳ (Bm i j))))
    (trans (sym (+-assoc _ _ _)) (+-cong (sym (e i j)) refl)))

  neg-·ʳ : ∀ {k q n} (L : Matrix k q) (B : Matrix q n) → (L · negM B) ≋ negM (L · B)
  neg-·ʳ L B = from-zero (L · B) (L · negM B) (neg-cancel L B)

  neg-·ˡ : ∀ {k p n} (D : Matrix k p) (X : Matrix p n) → (negM D · X) ≋ negM (D · X)
  neg-·ˡ D X = from-zero (D · X) (negM D · X) (neg-cancelˡ D X)

  -- a + −(a + −b) = b  and  a + (b + −a) = b
  cancel-outer : ∀ a b → (a + (- (a + (- b)))) ≈ b
  cancel-outer a b = trans (+-cong refl (trans (sym (⁻¹-∙-comm a (- b))) (+-cong refl (⁻¹-involutive b))))
    (trans (sym (+-assoc _ _ _)) (trans (+-cong (-‿inverseʳ a) refl) (+-identityˡ b)))

  cancel-inner : ∀ a b → (a + (b + (- a))) ≈ b
  cancel-inner a b = trans (+-cong refl (+-comm _ _))
    (trans (sym (+-assoc _ _ _)) (trans (+-cong (-‿inverseʳ a) refl) (+-identityˡ b)))

-- τ annihilates everything f annihilates: whenever K·datum f is a relation combination in B, K·datum τ is one in X.
Kills : ∀ {A B X} (f : Map A B) (τ : Map A X) → Set _
Kills {A} {B} {X} f τ = ∀ {p} (K : Matrix p (gen A)) → Through (ρ B) (K · datum f) → Through (ρ X) (K · datum τ)

module Colift {A B : Obj} (f : Map A B) (sp : Split f) {X : Obj} (τ : Map A X) (kills : Kills f τ) where
  open Split sp
  private
    F = datum f
    S = section
    T = relator
    t = datum τ

    -- S·F = I − T·ρB, so ρB·S and I − F·S both annihilate f up to relations.
    SF : (S · F) ≋ (I ⊞ negM (T · ρ B))
    SF = move I (S · F) (T · ρ B) splits

    row-through : Through (ρ B) ((ρ B · S) · F)
    row-through = (I ⊞ negM (ρ B · T)) , ≋-sym calc
      where
      calc : ((ρ B · S) · F) ≋ ((I ⊞ negM (ρ B · T)) · ρ B)
      calc = ≋-trans (·-assoc (ρ B) S F)
        (≋-trans (·-cong {A = ρ B} ≋-refl SF)
        (≋-trans (·-distribˡ-⊞ (ρ B) I (negM (T · ρ B)))
        (≋-trans (⊞-cong (·-identityʳ (ρ B)) (≋-trans (neg-·ʳ (ρ B) (T · ρ B))
          (λ i j → -‿cong (≋-sym (·-assoc (ρ B) T (ρ B)) i j))))
          (≋-sym (≋-trans (·-distribʳ-⊞ I (negM (ρ B · T)) (ρ B))
            (⊞-cong (·-identityˡ (ρ B)) (neg-·ˡ (ρ B · T) (ρ B))))))))

    gap-through : Through (ρ B) ((I ⊞ negM (F · S)) · F)
    gap-through = (F · T) , ≋-sym calc
      where
      Xm = (F · T) · ρ B
      expand : (F · (S · F)) ≋ (F ⊞ negM Xm)
      expand = ≋-trans (·-cong {A = F} ≋-refl SF)
        (≋-trans (·-distribˡ-⊞ F I (negM (T · ρ B)))
          (⊞-cong (·-identityʳ F) (≋-trans (neg-·ʳ F (T · ρ B)) (λ i j → -‿cong (≋-sym (·-assoc F T (ρ B)) i j)))))
      calc : ((I ⊞ negM (F · S)) · F) ≋ Xm
      calc = ≋-trans (·-distribʳ-⊞ I (negM (F · S)) F)
        (≋-trans (⊞-cong (·-identityˡ F)
          (≋-trans (neg-·ˡ (F · S) F) (λ i j → -‿cong (≋-trans (·-assoc F S F) expand i j))))
          (λ i j → cancel-outer (F i j) (Xm i j)))

  colift : Map B X
  colift = map (S · t) (proj₁ (kills (ρ B · S) row-through))
    (≋-trans (≋-sym (·-assoc (ρ B) S t)) (≋-sym (proj₂ (kills (ρ B · S) row-through))))

  colift-factors : (colift ∘ f) ≈P τ
  colift-factors = equal (proj₁ (kills (I ⊞ negM (F · S)) gap-through)) Zm chain
    where
    W = proj₁ (kills (I ⊞ negM (F · S)) gap-through)
    through : (W · ρ X) ≋ ((I ⊞ negM (F · S)) · t)
    through = proj₂ (kills (I ⊞ negM (F · S)) gap-through)
    expand : ((I ⊞ negM (F · S)) · t) ≋ (t ⊞ negM (F · (S · t)))
    expand = ≋-trans (·-distribʳ-⊞ I (negM (F · S)) t)
      (⊞-cong (·-identityˡ t) (≋-trans (neg-·ˡ (F · S) t) (λ i j → -‿cong (·-assoc F S t i j))))
    chain : ((datum f · datum colift) ⊞ (W · ρ X)) ≋ (t ⊞ (Zm · ρ X))
    chain = ≋-trans (⊞-cong ≋-refl (≋-trans through expand))
      (≋-trans (λ i j → cancel-inner ((F · (S · t)) i j) (t i j))
        (≋-sym (≋-trans (⊞-cong ≋-refl (zero-· (ρ X))) (⊞-zeroʳ t))))
