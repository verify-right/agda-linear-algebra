{-# OPTIONS --safe --without-K #-}
-- Extension of scalars along R → R/(a) on presentations, and its right exactness.
--
-- Reducing a finitely presented module modulo a scalar a adds the relations a·eᵢ:
--     reduce a X = ⟨ generators of X | a·e₁, …, a·e_g, relations of X ⟩                        (`reduce`).
-- A map keeps its datum and gains the block witness [[f, 0], [0, w]] (`reduce-map`): the relation a·eᵢ is sent to
-- a·f(eᵢ) = Σⱼ fᵢⱼ (a·eⱼ), a combination of the new relations, so the datum is its own witness there.
--
-- Right exactness is strict at the level of presentations: `coker (reduce-map a f)` and `reduce a (coker f)` have the
-- same relation rows, in the order a·e₁, …, a·e_g, relations of B, image of f, and differ only in how the relation
-- index set is bracketed. The two objects are therefore isomorphic in the Freyd category by maps whose datum is the
-- identity (`to`, `from`, `to-from`, `from-to`). Reducing a cokernel is the cokernel of the reduction: extension of
-- scalars along R → R/(a) is right exact, with no flatness hypothesis and no choice.
--
-- Why it is wanted: the hypothesis `Arithmetic.ExactSequenceSandwich.Certificate.layer` of agda-tensor-geometry is the
-- length form of this statement for a = πᵏ, namely exactness of A/𝔪ᵏA → B/𝔪ᵏB → C/𝔪ᵏC → 0. This module supplies that
-- exactness; deriving the numerical inequality additionally needs additivity of length along the reduced sequence,
-- which is not proved here.
-- Reference: Posur, "A constructive approach to Freyd categories", Appl. Categ. Struct. 29 (2021), §3, for the
-- presentation calculus. Right exactness of extension of scalars is classical (Weibel, §2.6, §3.2).
open import Algebra.Bundles using (CommutativeRing)
module Freyd.Reduction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; 0#; semiring; refl; sym; trans; *-cong; *-comm; *-assoc; zeroˡ; +-identityʳ; +-identityˡ; +-cong)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-identityˡ; ·-identityʳ;
  delta-left; delta-right; sum; sum-cong-≋; sum-zero; *-distribˡ-sum)
open import Matrix.BlockCat semiring using (hcat; vcat; hcat-vcat; vcat-cong)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; _⊞_; ⊞-cong; ≋⇒≈P; ≈P-trans; idM)
open import Freyd.Cokernel semiring using (coker; stack; stack-·)
open Obj
open Map

private
  Z : ∀ {m n} → Matrix m n
  Z _ _ = 0#

  scale : Carrier → ∀ {m n} → Matrix m n → Matrix m n
  scale a M i j = a * M i j

  zero-· : ∀ {m k n} (C : Matrix k n) → (Z {m} {k} · C) ≋ Z
  zero-· {k = k} C i j = trans (sum-cong-≋ {k} (λ l → zeroˡ (C l j))) (sum-zero k)

  ⊞-zeroʳ : ∀ {m n} (A : Matrix m n) → (A ⊞ Z) ≋ A
  ⊞-zeroʳ A i j = +-identityʳ _

  ⊞-zeroˡ : ∀ {m n} (A : Matrix m n) → (Z ⊞ A) ≋ A
  ⊞-zeroˡ A i j = +-identityˡ _

  -- A scalar multiple of the identity commutes with every matrix, both sides being the scaled matrix.
  scaleˡ : ∀ a {m n} (M : Matrix m n) → (scale a (I {m}) · M) ≋ scale a M
  scaleˡ a {m} M i j = trans (sum-cong-≋ {m} (λ l → *-assoc a (I i l) (M l j)))
    (trans (sym (*-distribˡ-sum a (λ l → I i l * M l j))) (*-cong refl (delta-left i (λ l → M l j))))

  scaleʳ : ∀ a {m n} (M : Matrix m n) → (M · scale a (I {n})) ≋ scale a M
  scaleʳ a {m} {n} M i j = trans (sum-cong-≋ {n} (λ l → inner l))
    (trans (sym (*-distribˡ-sum a (λ l → M i l * I l j))) (*-cong refl (delta-right j (λ l → M i l))))
    where
    inner : ∀ l → M i l * (a * I l j) ≈ a * (M i l * I l j)
    inner l = trans (*-cong refl (*-comm a (I l j))) (trans (sym (*-assoc (M i l) (I l j) a)) (*-comm (M i l * I l j) a))

------------------------------------------------------------------------
-- Reduction of objects and maps

reduce : Carrier → Obj → Obj
reduce a X = obj (gen X) (gen X ℕ.+ rel X) (stack (scale a I) (ρ X))

reduce-map : ∀ a {A B} (f : Map A B) → Map (reduce a A) (reduce a B)
reduce-map a {A} {B} f = map (datum f) (stack (hcat (datum f) Z) (hcat Z (witness f))) respects′
  where
  upper : (hcat (datum f) (Z {gen A} {rel B}) · vcat (scale a (I {gen B})) (ρ B)) ≋ scale a (datum f)
  upper = ≋-trans (hcat-vcat (datum f) Z (scale a I) (ρ B))
    (≋-trans (⊞-cong ≋-refl (zero-· (ρ B))) (≋-trans (⊞-zeroʳ _) (scaleʳ a (datum f))))
  lower : (hcat (Z {rel A} {gen B}) (witness f) · vcat (scale a (I {gen B})) (ρ B)) ≋ (witness f · ρ B)
  lower = ≋-trans (hcat-vcat Z (witness f) (scale a I) (ρ B))
    (≋-trans (⊞-cong (zero-· (scale a I)) ≋-refl) (⊞-zeroˡ (witness f · ρ B)))
  respects′ : (ρ (reduce a A) · datum f) ≋ (stack (hcat (datum f) Z) (hcat Z (witness f)) · ρ (reduce a B))
  respects′ = ≋-trans (stack-· (scale a I) (ρ A) (datum f))
    (≋-trans (vcat-cong (≋-trans (scaleˡ a (datum f)) (≋-sym upper)) (≋-trans (respects f) (≋-sym lower)))
      (≋-sym (stack-· (hcat (datum f) Z) (hcat Z (witness f)) (ρ (reduce a B)))))

------------------------------------------------------------------------
-- Right exactness: reducing a cokernel is the cokernel of the reduction.
--
-- Both objects have the generators of B and the relation rows a·e₁, …, a·e_g, relations of B, image of f; they differ
-- only in the bracketing of the relation index set, so the identity datum is a map in both directions, with witnesses
-- the 0/1 matrices that rebracket the rows.

module _ (a : Carrier) {A B : Obj} (f : Map A B) where

  private
    g = gen B
    r = rel B
    s = gen A
    aI = scale a (I {g})
    -- relations of coker f, and of the reduction of B
    cf : Matrix (r ℕ.+ s) g
    cf = stack (ρ B) (datum f)
    rB : Matrix (g ℕ.+ r) g
    rB = stack aI (ρ B)

  -- The relation matrix of `reduce a (coker f)`: rows a·eᵢ, then relations of B, then the image of f.
  outer : Matrix (g ℕ.+ (r ℕ.+ s)) g
  outer = stack aI cf

  -- The relation matrix of `coker (reduce-map a f)`: the same rows, bracketed the other way.
  inner : Matrix ((g ℕ.+ r) ℕ.+ s) g
  inner = stack rB (datum f)

  private
    Zs : ∀ {m n} → Matrix m n
    Zs _ _ = 0#

    -- row blocks of the two rebracketing matrices
    w₁ : Matrix g ((g ℕ.+ r) ℕ.+ s)
    w₁ = hcat (hcat (I {g}) (Zs {g} {r})) (Zs {g} {s})
    w₂ : Matrix r ((g ℕ.+ r) ℕ.+ s)
    w₂ = hcat (hcat (Zs {r} {g}) (I {r})) (Zs {r} {s})
    w₃ : Matrix s ((g ℕ.+ r) ℕ.+ s)
    w₃ = hcat (Zs {s} {g ℕ.+ r}) (I {s})
    v₁ : Matrix g (g ℕ.+ (r ℕ.+ s))
    v₁ = hcat (I {g}) (Zs {g} {r ℕ.+ s})
    v₂ : Matrix r (g ℕ.+ (r ℕ.+ s))
    v₂ = hcat (Zs {r} {g}) (hcat (I {r}) (Zs {r} {s}))
    v₃ : Matrix s (g ℕ.+ (r ℕ.+ s))
    v₃ = hcat (Zs {s} {g}) (hcat (Zs {s} {r}) (I {s}))

    W : Matrix (g ℕ.+ (r ℕ.+ s)) ((g ℕ.+ r) ℕ.+ s)
    W = stack w₁ (stack w₂ w₃)
    V : Matrix ((g ℕ.+ r) ℕ.+ s) (g ℕ.+ (r ℕ.+ s))
    V = stack (stack v₁ v₂) v₃

    -- Each row block selects one block of rows.
    pick : ∀ {m p q n} (X : Matrix m p) (Y : Matrix p n) (N : Matrix q n) → (hcat X (Zs {m} {q}) · vcat Y N) ≋ (X · Y)
    pick X Y N = ≋-trans (hcat-vcat X Zs Y N) (≋-trans (⊞-cong ≋-refl (zero-· N)) (⊞-zeroʳ _))

    pick′ : ∀ {m p q n} (Y : Matrix p n) (X : Matrix m q) (N : Matrix q n) → (hcat (Zs {m} {p}) X · vcat Y N) ≋ (X · N)
    pick′ Y X N = ≋-trans (hcat-vcat Zs X Y N) (≋-trans (⊞-cong (zero-· Y) ≋-refl) (⊞-zeroˡ _))

    W-rows : (W · inner) ≋ outer
    W-rows = ≋-trans (stack-· w₁ (stack w₂ w₃) inner)
      (vcat-cong (≋-trans (pick (hcat (I {g}) Zs) rB (datum f)) (≋-trans (pick (I {g}) aI (ρ B)) (·-identityˡ aI)))
        (≋-trans (stack-· w₂ w₃ inner)
          (vcat-cong (≋-trans (pick (hcat (Zs {r} {g}) (I {r})) rB (datum f)) (≋-trans (pick′ aI (I {r}) (ρ B)) (·-identityˡ (ρ B))))
                     (≋-trans (pick′ rB (I {s}) (datum f)) (·-identityˡ (datum f))))))

    V-rows : (V · outer) ≋ inner
    V-rows = ≋-trans (stack-· (stack v₁ v₂) v₃ outer)
      (vcat-cong (≋-trans (stack-· v₁ v₂ outer)
                   (vcat-cong (≋-trans (pick (I {g}) aI cf) (·-identityˡ aI))
                              (≋-trans (pick′ aI (hcat (I {r}) (Zs {r} {s})) cf) (≋-trans (pick (I {r}) (ρ B) (datum f)) (·-identityˡ (ρ B))))))
                 (≋-trans (pick′ aI (hcat (Zs {s} {r}) (I {s})) cf) (≋-trans (pick′ (ρ B) (I {s}) (datum f)) (·-identityˡ (datum f)))))

  to : Map (reduce a (coker f)) (coker (reduce-map a f))
  to = map I W (≋-trans (·-identityʳ outer) (≋-sym W-rows))

  from : Map (coker (reduce-map a f)) (reduce a (coker f))
  from = map I V (≋-trans (·-identityʳ inner) (≋-sym V-rows))

  to-from : (to ∘ from) ≈P idM (coker (reduce-map a f))
  to-from = ≋⇒≈P (·-identityˡ I)

  from-to : (from ∘ to) ≈P idM (reduce a (coker f))
  from-to = ≋⇒≈P (·-identityˡ I)
