{-# OPTIONS --safe --without-K #-}
-- The characteristic polynomial of the companion matrix.
--
-- Over any commutative ring, for f = g₀ + … + g_m X^m + X^(m+1) with
-- companion matrix C:
--   * `det-companion`: det (X·I − C) = f.
-- Proof: expand along the first row. Its nonzero entries are X in column 0
-- and g₀ in the last column. The first minor is X·I − C′ for
-- C′ the companion matrix of (f − g₀)/X; the second is triangular with
-- diagonal −1.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
--   University Press, 2013, Theorem 3.3.14.
-- Related formalization: TauCeti `Polynomial.charpoly_companion`
--   (TauCeti/LinearAlgebra/Matrix/Charpoly/Companion.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
module Matrix.CompanionCharPoly {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Polynomial.ListRing (record { isCommutativeRing = isRing }) using (X-shift; cons-decompose)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ; inject₁; punchIn)
open import Data.Fin.Properties using (toℕ-fromℕ)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂)
import Matrix.Companion as Companion
import Matrix.Resultant as Resultant
open import Algebra.FreeAlgebraNormCharpoly Ring using (module Shift; K)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (I; sum; sum-cong-≋; delta-left)
open import Matrix.Base (CommutativeRing.semiring Ring) using () renaming (I to Iᴿ)
open import Matrix.Determinant polyRing using (det; det-cong)
open import Matrix.Determinant.Triangular polyRing using (prod; upper)
open import Matrix.LaplaceFirstRow polyRing using (ep; minor; det-first-row)
open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid polyRing)
open Shift polyRing using (shift)
private
  module Q = CommutativeRing polyRing
  module C₀ = CommutativeRing Ring

companion : ∀ m → (ℕ → R) → Fin (suc m) → Fin (suc m) → R
companion m g = Companion.C Ring m g

monicPoly : ∀ m → (ℕ → R) → Poly
monicPoly m g = Resultant.monic isRing m g

-- X·I − C
XI−C : ∀ m → (ℕ → R) → Fin (suc m) → Fin (suc m) → Poly
XI−C m g = shift X (K (companion m g))

open import Algebra.Properties.Ring Q.ring using (-1*x≈-x; -‿involutive; -‿distribˡ-*; -‿distribʳ-*; -0#≈0#)

ep-square : ∀ n → ep n *ₚ ep n ≈ₚ const 1#
ep-square zero = Q.*-identityˡ (const 1#)
ep-square (suc n) = Q.trans (Q.sym (-‿distribˡ-* (ep n) (Q.- ep n)))
  (Q.trans (Q.-‿cong (Q.sym (-‿distribʳ-* (ep n) (ep n))))
  (Q.trans (-‿involutive _) (ep-square n)))

punchIn-last : ∀ {n} (j : Fin n) → punchIn (fromℕ n) j ≡ inject₁ j
punchIn-last F.zero = refl
punchIn-last (F.suc j) = cong F.suc (punchIn-last j)

private
  const-cong : ∀ {a b} → a ≡ b → const a ≈ₚ const b
  const-cong refl = ≈-refl

  const-0 : const 0# ≈ₚ []
  const-0 = coeffs λ { zero → refl ; (suc d) → refl }

  const-I : ∀ {n} (i j : Fin n) → const (Iᴿ i j) ≈ₚ I i j
  const-I F.zero F.zero = ≈-refl
  const-I F.zero (F.suc j) = const-0
  const-I (F.suc i) F.zero = const-0
  const-I (F.suc i) (F.suc j) = const-I i j

  sh-inject : ∀ {n} h (i j : Fin (suc n)) → Iᴿ (inject₁ i) (F.suc j) ≡ Companion.sh Ring n h Iᴿ i j
  sh-inject h F.zero j = refl
  sh-inject h (F.suc i) j = refl

  I-inject : ∀ {n} (i j : Fin n) → Iᴿ (inject₁ i) (inject₁ j) ≡ Iᴿ i j
  I-inject F.zero F.zero = refl
  I-inject F.zero (F.suc j) = refl
  I-inject (F.suc i) F.zero = refl
  I-inject (F.suc i) (F.suc j) = I-inject i j

  I-last-inject : ∀ {n} (j : Fin n) → Iᴿ (fromℕ n) (inject₁ j) ≡ 0#
  I-last-inject F.zero = refl
  I-last-inject (F.suc j) = I-last-inject j

  I-below : ∀ {n} (i j : Fin n) → toℕ j ≤ toℕ i → I (F.suc i) (inject₁ j) ≡ []
  I-below i F.zero _ = refl
  I-below (F.suc i) (F.suc j) (s≤s le) = I-below i j le

  prod-neg : ∀ n → prod {n} (λ _ → Q.- const 1#) ≈ₚ ep n
  prod-neg zero = ≈-refl
  prod-neg (suc n) = Q.trans (Q.*-congˡ {Q.- const 1#} (prod-neg n)) (-1*x≈-x (ep n))

  tail-suc : ∀ m m′ g k j → Resultant.tail-poly isRing m (λ i → g (suc i)) k j ≡ Resultant.tail-poly isRing m′ g k (suc j)
  tail-suc m m′ g zero j = refl
  tail-suc m m′ g (suc k) j = cong (g (suc j) ∷_) (tail-suc m m′ g k (suc j))

  -- M·a − const c, for the entries with known δ and companion coefficient.
  entry : ∀ {x y d c} → x ≈ₚ d → y ≡ c → X *ₚ x +ₚ (-ₚ const y) ≈ₚ X *ₚ d +ₚ (-ₚ const c)
  entry {x} {y} e refl = Q.+-cong (Q.*-congˡ {X} e) (≈-refl { -ₚ const y})

  zero-entry : X *ₚ [] +ₚ (-ₚ const 0#) ≈ₚ []
  zero-entry = Q.trans (Q.+-cong (Q.zeroʳ X) (Q.trans (Q.-‿cong const-0) -0#≈0#)) (Q.+-identityˡ [])

det-companion : ∀ m g → det (XI−C m g) ≈ₚ monicPoly m g
det-companion zero g = Q.trans (upper (XI−C zero g) (λ { F.zero F.zero () }))
  (Q.trans (Q.*-identityʳ _) single)
  where
  single : XI−C zero g F.zero F.zero ≈ₚ monicPoly zero g
  single = begin
    X *ₚ const 1# +ₚ (-ₚ const (companion zero g F.zero F.zero))
      ≈⟨ Q.+-cong (Q.*-identityʳ X) (coeffs {p = -ₚ const (companion zero g F.zero F.zero)} {const (g 0)}
           λ { zero → value ; (suc d) → refl }) ⟩
    X +ₚ const (g 0)
      ≈⟨ Q.+-comm X (const (g 0)) ⟩
    const (g 0) +ₚ X
      ≈⟨ Q.+-cong (≈-refl {const (g 0)}) (≈-sym (Q.*-identityʳ X)) ⟩
    const (g 0) +ₚ X *ₚ const 1#
      ≈⟨ ≈-sym (cons-decompose (g 0) (const 1#)) ⟩
    g 0 ∷ 1# ∷ [] ∎
    where
    open import Algebra.Properties.Ring C₀.ring using () renaming (-‿involutive to neg-neg)
    value : - companion zero g F.zero F.zero ≡ g 0
    value = trans (cong -_ (trans (C₀.+-identityˡ _) (C₀.*-identityʳ _))) (neg-neg (g 0))
det-companion (suc m) g = begin
  det M
    ≈⟨ det-first-row M ⟩
  sum term
    ≈⟨ Q.+-cong first rest ⟩
  X *ₚ f′ +ₚ const (g 0)
    ≈⟨ Q.+-comm (X *ₚ f′) (const (g 0)) ⟩
  const (g 0) +ₚ X *ₚ f′
    ≈⟨ ≈-sym (cons-decompose (g 0) f′) ⟩
  g 0 ∷ f′ ∎
  where
  M = XI−C (suc m) g
  g′ : ℕ → R
  g′ i = g (suc i)
  f′ = Resultant.tail-poly isRing (suc m) g (suc m) 1
  term : Fin (suc (suc m)) → Poly
  term a = ep (toℕ a) *ₚ (M F.zero a *ₚ det (minor a M))

  head-entry : M F.zero F.zero ≈ₚ X
  head-entry = Q.trans (Q.+-cong (Q.*-identityʳ X) (Q.trans (Q.-‿cong (Q.trans (const-cong
      (trans (C₀.+-identityˡ _) (C₀.zeroʳ _))) const-0)) -0#≈0#)) (Q.+-identityʳ X)

  minor-zero : ∀ i j → minor F.zero M i j ≈ₚ XI−C m g′ i j
  minor-zero i j = entry ≈-refl (cong₂ C₀._+_ (sh-inject g′ i j) refl)

  first : term F.zero ≈ₚ X *ₚ f′
  first = Q.trans (Q.*-identityˡ _) (Q.*-cong head-entry
    (Q.trans (det-cong {M = minor F.zero M} {N = XI−C m g′} minor-zero)
    (Q.trans (det-companion m g′) (Q.reflexive (tail-suc m (suc m) g (suc m) 0)))))

  -- The minor of the last column.
  N = minor (F.suc (fromℕ m)) M

  N-entry : ∀ i j → N i j ≈ₚ X *ₚ I (F.suc i) (inject₁ j) +ₚ (-ₚ const (Iᴿ i j))
  N-entry i j = Q.trans (Q.reflexive (cong (M (F.suc i)) (punchIn-last j)))
    (entry ≈-refl (trans (cong₂ C₀._+_ (I-inject i j)
      (trans (cong (- g (suc (toℕ i)) *_) (I-last-inject j)) (C₀.zeroʳ _))) (C₀.+-identityʳ _)))

  triangular : ∀ i j → j F.< i → N i j ≈ₚ []
  triangular i j j<i = Q.trans (N-entry i j)
    (Q.trans (entry (Q.reflexive (I-below i j (<⇒≤ j<i))) (off i j j<i)) zero-entry)
    where
    open import Data.Nat.Properties using (<⇒≤)
    off : ∀ {n} (i j : Fin n) → j F.< i → Iᴿ i j ≡ 0#
    off (F.suc i) F.zero _ = refl
    off (F.suc i) (F.suc j) (s≤s lt) = off i j lt

  diagonal : ∀ i → N i i ≈ₚ Q.- const 1#
  diagonal i = Q.trans (N-entry i i)
    (Q.trans (entry (Q.reflexive (I-below i i ≤-refl)) (one i))
    (Q.trans (Q.+-cong (Q.zeroʳ X) (≈-refl {Q.- const 1#})) (Q.+-identityˡ _)))
    where
    one : ∀ {n} (i : Fin n) → Iᴿ i i ≡ 1#
    one F.zero = refl
    one (F.suc i) = one i

  det-N : det N ≈ₚ ep (suc m)
  det-N = Q.trans (upper N triangular) (Q.trans (prod-diag N diagonal) (prod-neg (suc m)))
    where
    prod-diag : ∀ {n} (A : Fin n → Fin n → Poly) → (∀ i → A i i ≈ₚ Q.- const 1#) →
      prod (λ i → A i i) ≈ₚ prod {n} (λ _ → Q.- const 1#)
    prod-diag A e = prod-cong e
      where open import Matrix.Determinant.Triangular polyRing using (prod-cong)

  last-entry : ∀ a → M F.zero (F.suc a) ≈ₚ I (fromℕ m) a *ₚ const (g 0)
  last-entry a = Q.trans (Q.+-cong (Q.zeroʳ X) (≈-refl { -ₚ const (companion (suc m) g F.zero (F.suc a))}))
    (Q.trans (Q.+-identityˡ _)
    (Q.trans (coeffs {p = -ₚ const (companion (suc m) g F.zero (F.suc a))} {const (Iᴿ (fromℕ m) a * g 0)}
                λ { zero → value ; (suc d) → refl })
    (Q.trans (const-* (fromℕ m) a) (Q.*-congʳ {const (g 0)} (const-I (fromℕ m) a)))))
    where
    open import Algebra.Properties.Ring C₀.ring using () renaming (-‿distribˡ-* to neg-*; -‿involutive to neg-neg)
    δ = Iᴿ (fromℕ m) a
    value : - companion (suc m) g F.zero (F.suc a) ≡ δ * g 0
    value = trans (cong -_ (trans (C₀.+-identityˡ _) (sym (neg-* (g 0) δ))))
      (trans (neg-neg _) (C₀.*-comm (g 0) δ))
    const-* : ∀ {n} (i j : Fin n) → const (Iᴿ i j * g 0) ≈ₚ const (Iᴿ i j) *ₚ const (g 0)
    const-* i j = coeffs λ { zero → sym (C₀.+-identityʳ _) ; (suc d) → refl }

  h : Fin (suc m) → Poly
  h a = ep (suc (toℕ a)) *ₚ (const (g 0) *ₚ det (minor (F.suc a) M))

  regroup : ∀ a → term (F.suc a) ≈ₚ I (fromℕ m) a *ₚ h a
  regroup a = Q.trans (Q.*-congˡ {e} {M F.zero (F.suc a) *ₚ d} {δ *ₚ (c *ₚ d)}
      (Q.trans (Q.*-congʳ {d} {M F.zero (F.suc a)} {δ *ₚ c} (last-entry a)) (Q.*-assoc δ c d)))
    (x∙yz≈y∙xz e δ (c *ₚ d))
    where
    open import Algebra.Properties.CommutativeSemigroup Q.*-commutativeSemigroup using (x∙yz≈y∙xz)
    e = ep (suc (toℕ a))
    δ = I (fromℕ m) a
    c = const (g 0)
    d = det (minor (F.suc a) M)

  rest : sum (λ a → term (F.suc a)) ≈ₚ const (g 0)
  rest = begin
    sum (λ a → term (F.suc a))
      ≈⟨ sum-cong-≋ {suc m} {λ a → term (F.suc a)} {λ a → I (fromℕ m) a *ₚ h a} regroup ⟩
    sum (λ a → I (fromℕ m) a *ₚ h a)
      ≈⟨ delta-left (fromℕ m) h ⟩
    ep (suc (toℕ (fromℕ m))) *ₚ (const (g 0) *ₚ det N)
      ≈⟨ Q.*-cong (Q.reflexive (cong (λ k → ep (suc k)) (toℕ-fromℕ m))) (Q.*-congˡ {const (g 0)} det-N) ⟩
    ep (suc m) *ₚ (const (g 0) *ₚ ep (suc m))
      ≈⟨ x∙yz≈y∙xz (ep (suc m)) (const (g 0)) (ep (suc m)) ⟩
    const (g 0) *ₚ (ep (suc m) *ₚ ep (suc m))
      ≈⟨ Q.*-congˡ {const (g 0)} (ep-square (suc m)) ⟩
    const (g 0) *ₚ const 1#
      ≈⟨ Q.*-identityʳ _ ⟩
    const (g 0) ∎
    where open import Algebra.Properties.CommutativeSemigroup Q.*-commutativeSemigroup using (x∙yz≈y∙xz)
