{-# OPTIONS --safe --without-K #-}
-- Unoriented incidence matrices of bipartite graphs are totally unimodular.
--
-- The unoriented incidence matrix U has entries 1 at both endpoints of an edge.  Given a proper vertex
-- 2-colouring side, let σ v = +1 on `true` vertices and -1 on `false` ones, and orient every edge from its
-- `false` end to its `true` end.  Then U v e = σ v · (oriented incidence) v e, so each minor of U is
-- ∏ σ(vᵢ) times a minor of the oriented incidence matrix (`Matrix.IncidenceMinors`), hence 0 or ±1.
-- The unoriented triangle has determinant 2 (`triangle-det`): the colouring hypothesis cannot be dropped.
-- Reference: Schrijver, Theory of Linear and Integer Programming, §19.3 (bipartite incidence matrices).
module Matrix.IncidenceUnoriented where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Integer.Base using (ℤ; -_; _+_; _*_; 0ℤ; 1ℤ)
open import Data.Integer.Properties as Z using (+-*-commutativeRing; *-zeroʳ; +-comm)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Matrix.IncidenceMinors using (Small; neg; nil; pos; Small-mul; Small-neg; δ; hit; miss; incidence;
  incidence-minors; Injection)
open import Matrix.Determinant +-*-commutativeRing using (det; det-cong; det-row-scale; ∏)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (contradiction)

private variable m n : ℕ

unoriented : (src dst : Fin n → Fin m) → Fin m → Fin n → ℤ
unoriented src dst i j = δ i (dst j) + δ i (src j)

-- A proper 2-colouring: the endpoints of every edge have different colours.
Proper : (Fin m → Bool) → (src dst : Fin n → Fin m) → Set
Proper side src dst = ∀ e → side (src e) ≡ not (side (dst e))

sg : Bool → ℤ
sg true = 1ℤ
sg false = - 1ℤ

sg-small : ∀ b → Small (sg b)
sg-small true = pos
sg-small false = neg

private
  at-first : ∀ {x y s} → x ≡ 1ℤ → y ≡ 0ℤ → s ≡ 1ℤ → x + y ≡ s * (x + (- y))
  at-first refl refl refl = refl

  at-second : ∀ {x y s} → x ≡ 0ℤ → y ≡ 1ℤ → s ≡ - 1ℤ → x + y ≡ s * (x + (- y))
  at-second refl refl refl = refl

  at-neither : ∀ {x y} s → x ≡ 0ℤ → y ≡ 0ℤ → x + y ≡ s * (x + (- y))
  at-neither s refl refl = sym (*-zeroʳ s)

  entry : (a b v : Fin m) → a ≢ b → (s : ℤ) → (v ≡ a → s ≡ 1ℤ) → (v ≡ b → s ≡ - 1ℤ) →
    δ v a + δ v b ≡ s * (δ v a + (- δ v b))
  entry a b v ne s sa sb = cases (v ≟ a) (v ≟ b)
    where
    cases : Dec (v ≡ a) → Dec (v ≡ b) → δ v a + δ v b ≡ s * (δ v a + (- δ v b))
    cases (yes va) (yes vb) = contradiction (trans (sym va) vb) ne
    cases (yes va) (no nb) = at-first (hit va) (miss nb) (sa va)
    cases (no na) (yes vb) = at-second (miss na) (hit vb) (sb vb)
    cases (no na) (no nb) = at-neither s (miss na) (miss nb)

-- Orient each edge from its `false` end to its `true` end.
orientSrc orientDst : (side : Fin m → Bool) (src dst : Fin n → Fin m) → Fin n → Fin m
orientSrc side src dst e = if side (dst e) then src e else dst e
orientDst side src dst e = if side (dst e) then dst e else src e

private
  -- a has colour ca, b the other colour; both orientations of the lemma
  twist : (side : Fin m → Bool) (a b v : Fin m) → side a ≡ true → side b ≡ false →
    δ v a + δ v b ≡ sg (side v) * (δ v a + (- δ v b))
  twist side a b v ha hb = entry a b v ne (sg (side v))
    (λ e → cong sg (trans (cong side e) ha)) (λ e → cong sg (trans (cong side e) hb))
    where
    ne : a ≢ b
    ne e = contradiction (trans (sym ha) (trans (cong side e) hb)) λ ()

  factor : (side : Fin m → Bool) (src dst : Fin n → Fin m) → Proper side src dst → (v : Fin m) (e : Fin n) →
    unoriented src dst v e ≡ sg (side v) * incidence (orientSrc side src dst) (orientDst side src dst) v e
  factor side src dst p v e = go (side (dst e)) refl (p e)
    where
    go : (b : Bool) → side (dst e) ≡ b → side (src e) ≡ not (side (dst e)) →
      unoriented src dst v e ≡ sg (side v) * incidence (orientSrc side src dst) (orientDst side src dst) v e
    go true h q rewrite h = twist side (dst e) (src e) v h q
    go false h q rewrite h = trans (+-comm (δ v (dst e)) (δ v (src e))) (twist side (src e) (dst e) v q h)

  prodSmall : ∀ k (x : Fin k → ℤ) → (∀ i → Small (x i)) → Small (∏ x)
  prodSmall zero x h = pos
  prodSmall (suc k) x h = Small-mul (h zero) (prodSmall k (λ i → x (suc i)) (λ i → h (suc i)))

-- Every minor of the unoriented incidence matrix of a bipartite graph is 0 or ±1.
unoriented-minors : (side : Fin m → Bool) (src dst : Fin n → Fin m) → Proper side src dst →
  ∀ {k} (v : Fin k → Fin m) → Injection v → (e : Fin k → Fin n) →
  Small (det (λ i j → unoriented src dst (v i) (e j)))
unoriented-minors side src dst p {k} v iv e =
  subst Small (sym (trans (det-cong (λ i j → factor side src dst p (v i) (e j)))
    (det-row-scale (λ i → sg (side (v i))) _)))
    (Small-mul (prodSmall k (λ i → sg (side (v i))) (λ i → sg-small (side (v i))))
      (incidence-minors (orientSrc side src dst) (orientDst side src dst) v iv e))

-- The unoriented triangle: its determinant is -2, so the minors are not all 0 or ±1.
triangle : Fin 3 → Fin 3
triangle zero = suc zero
triangle (suc zero) = suc (suc zero)
triangle (suc (suc zero)) = zero

triangle-det : det (unoriented (λ e → e) triangle) ≡ Data.Integer.Base.+ 2
triangle-det = refl
