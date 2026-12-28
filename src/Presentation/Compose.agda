{-# OPTIONS --safe --without-K #-}
-- Composition of kernel-presented linear relations by eliminating the intermediate variable.
--
--   R(x,y) : A x + B y = 0        S(y,z) : C y + D z = 0
--
-- A pair (x,z) is related by the composite exactly when the system  M y = v(x,z)  is solvable, where
--   M = [B; C],   v(x,z) = [−A x; −D z].
-- By image–annihilator duality (`Presentation.Image`) this system is solvable iff  N v = 0,  where the
-- rows of N = `annihilator M` are the certified left annihilators of M. So the composite is presented by
--   Comp(x,z) : N [−A x; −D z] = 0.
-- `project` sends a witness y to the composite equations; `reconstruct` recovers a witness from them.
-- They give mutual implication of inhabitation, not an equivalence of witness types: `reconstruct`
-- returns some witness, and the witnesses over (x,z) form a torsor under ker M.
-- Reuses `Presentation.Image` (duality); no new elimination algorithm.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
module Presentation.Compose {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot)
open import Data.Vec.Functional using (_++_)
open import Matrix.Concat using (vcat)
open import Presentation.Image isField inverse nontrivial using (annihilator; colspace⇒annihilated; annihilated⇒colspace)
open CommutativeRing Field using (0#; -_; +-assoc; +-comm; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ) renaming (_+_ to _⊞_)

private
  eq-neg : ∀ u w → u ⊞ w ≡ 0# → w ≡ - u
  eq-neg u w e = trans (sym (+-identityˡ w))
    (trans (cong (λ t → t ⊞ w) (sym (-‿inverseˡ u)))
      (trans (+-assoc (- u) u w) (trans (cong (λ t → (- u) ⊞ t) e) (+-identityʳ (- u)))))

  eq-negˡ : ∀ u w → u ⊞ w ≡ 0# → u ≡ - w
  eq-negˡ u w e = eq-neg w u (trans (+-comm w u) e)

  neg-eqˡ : ∀ u w → u ≡ - w → u ⊞ w ≡ 0#
  neg-eqˡ u w e = trans (cong (λ t → t ⊞ w) e) (-‿inverseˡ w)

  neg-eq : ∀ u w → w ≡ - u → u ⊞ w ≡ 0#
  neg-eq u w e = trans (cong (λ t → u ⊞ t) e) (-‿inverseʳ u)

module _ {m n a b c : ℕ} (A : Matrix m a) (B : Matrix m b) (C : Matrix n b) (D : Matrix n c) where

  R : Row a → Row b → Set
  R x y = ∀ i → dot (A i) x ⊞ dot (B i) y ≡ 0#

  S : Row b → Row c → Set
  S y z = ∀ i → dot (C i) y ⊞ dot (D i) z ≡ 0#

  -- The elimination system  M y = v(x,z).
  M : Matrix (m ℕ.+ n) b
  M = vcat B C

  v : Row a → Row c → Row (m ℕ.+ n)
  v x z = (λ i → - dot (A i) x) ++ (λ i → - dot (D i) z)

  -- Composite presentation: N v(x,z) = 0 for the certified left annihilator N of M.
  Comp : Row a → Row c → Set
  Comp x z = ∀ k → dot (annihilator M k) (v x z) ≡ 0#

  Solves : Row a → Row c → Row b → Set
  Solves x z y = ∀ i → dot (M i) y ≡ v x z i

  -- R ∧ S  ⇒  M y = v
  to-solves : ∀ x y z → R x y → S y z → Solves x z y
  to-solves x y z r s i = pick (splitAt _ i)
    where
    pick : ∀ t → dot ([ B , C ] t) y ≡ [ (λ i′ → - dot (A i′) x) , (λ i′ → - dot (D i′) z) ] t
    pick (inj₁ i′) = eq-neg _ _ (r i′)
    pick (inj₂ j) = eq-negˡ _ _ (s j)

  -- M y = v  ⇒  R ∧ S
  from-solves : ∀ x y z → Solves x z y → R x y × S y z
  from-solves x y z sol = (λ i′ → neg-eq _ _ (top i′)) , (λ j → neg-eqˡ _ _ (bot j))
    where
    top : ∀ i′ → dot (B i′) y ≡ - dot (A i′) x
    top i′ = trans (cong (λ t → dot ([ B , C ] t) y) (sym e)) (trans (sol (i′ ↑ˡ _)) (cong [ (λ i″ → - dot (A i″) x) , (λ i″ → - dot (D i″) z) ] e))
      where e = splitAt-↑ˡ _ i′ _
    bot : ∀ j → dot (C j) y ≡ - dot (D j) z
    bot j = trans (cong (λ t → dot ([ B , C ] t) y) (sym e)) (trans (sol (_ ↑ʳ j)) (cong [ (λ i″ → - dot (A i″) x) , (λ i″ → - dot (D i″) z) ] e))
      where e = splitAt-↑ʳ _ _ j

  -- Project a witness into the composite equations.
  project : ∀ x z → (Σ (Row b) λ y → R x y × S y z) → Comp x z
  project x z (y , r , s) = colspace⇒annihilated M (v x z) (y , to-solves x y z r s)

  -- Reconstruct a witness from the composite equations.
  reconstruct : ∀ x z → Comp x z → Σ (Row b) λ y → R x y × S y z
  reconstruct x z comp with annihilated⇒colspace M (v x z) comp
  ... | y , sol = y , from-solves x y z sol
