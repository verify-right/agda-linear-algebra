{-# OPTIONS --safe --without-K #-}
-- The top coefficient of the determinant of a polynomial matrix.
--
-- Let B be an n×n matrix over A[x] whose row i has all entries of degree
-- at most ρᵢ, and N = Σᵢ ρᵢ. Then deg det B ≤ N, and the coefficient of x^N
-- in det B is det L, where Lᵢⱼ is the coefficient of x^{ρᵢ} in Bᵢⱼ
-- (`det-top`, `det-below`). Proof: in the Leibniz sum each product
-- B_{1σ₁}⋯B_{nσₙ} has degree ≤ N and top coefficient L_{1σ₁}⋯L_{nσₙ}
-- (`top-*`), and taking a coefficient is additive and commutes with the
-- constant signs (`Matrix.Determinant.Hom.ε-hom` for the embedding
-- A → A[x]).
--
-- Reference: C. Hess, Computing Riemann–Roch spaces in algebraic function
--   fields and related topics, J. Symbolic Comput. 33 (2002) 425–445,
--   doi:10.1006/jsco.2001.0513, proof of Lemma 4.1 (iv) (the coefficient
--   of the leading term of det is the determinant of leading coefficients).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Matrix.DeterminantTopCoefficient {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Algebra.Polynomial.DegreeBound isRing using (Below; below; vanish; below-*; below-cong)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.List.Base using ([]; _∷_)
open import Function.Base using (_∘_)
open import Data.Unit.Base using (⊤)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)

open CommutativeRing Ring using (zeroˡ; zeroʳ; +-identityˡ; +-identityʳ; *-identityʳ)
module P = CommutativeRing polyRing
import Matrix.Determinant.Base Ring as DA
import Matrix.Determinant.Base polyRing as DP
open import Matrix.Determinant.Sign Ring using () renaming (ε to εA)
open import Matrix.Determinant.Sign polyRing using () renaming (ε to εP)
open import Algebra.Properties.CommutativeMonoid.Sum P.+-commutativeMonoid using () renaming (sum to sumP)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using () renaming (sum to sumA; sum-cong-≋ to sumA-cong)

------------------------------------------------------------------------
-- The embedding of constants is a ring homomorphism.

const-hom : IsRingHomomorphism (CommutativeRing.rawRing Ring) (CommutativeRing.rawRing polyRing) const
const-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ { refl → ≈-refl } }
          ; homo = λ a b → coeffs λ { zero → sym (coeff-+ (const a) (const b) 0) ; (suc k) → sym (trans (coeff-+ (const a) (const b) (suc k)) (+-identityˡ 0#)) } }
        ; ε-homo = coeffs λ { zero → refl ; (suc k) → refl } }
      ; *-homo = λ a b → ≈-sym (≈-trans (*-const (const a) b) (coeffs λ { zero → *-comm-A b a ; (suc k) → refl })) }
    ; 1#-homo = ≈-refl }
  ; -‿homo = λ a → ≈-sym (coeffs λ { zero → coeff-neg (const a) 0 ; (suc k) → trans (coeff-neg (const a) (suc k)) neg0 }) }
  where
  *-comm-A : ∀ x y → x * y ≡ y * x
  *-comm-A = CommutativeRing.*-comm Ring
  neg0 : - 0# ≡ 0#
  neg0 = trans (sym (+-identityˡ (- 0#))) (CommutativeRing.-‿inverseʳ Ring 0#)

import Matrix.Determinant.Hom Ring polyRing const const-hom as H

------------------------------------------------------------------------
-- The top coefficient of a product.

top-* : ∀ {p q} a b → Below p (suc a) → Below q (suc b) → coeff (p *ₚ q) (a ℕ.+ b) ≡ coeff p a * coeff q b
top-* {[]} {q} a b B C = sym (zeroˡ _)
top-* {c ∷ p} {q} zero b B C = trans (coeff-*-cons c p q b) (trans (cong (c * coeff q b +_) (rest b)) (+-identityʳ _))
  where
  rest : ∀ k → coeff (0# ∷ p *ₚ q) k ≡ 0#
  rest zero = refl
  rest (suc k) = at (zero-* {p} q (coeffs λ i → vanish B (suc i) (s≤s z≤n))) k
top-* {c ∷ p} {q} (suc a) b B C = trans (coeff-*-cons c p q (suc (a ℕ.+ b)))
  (trans (cong₂ _+_ (trans (cong (c *_) (vanish C (suc (a ℕ.+ b)) (s≤s (ℕP.m≤n+m b a)))) (zeroʳ c))
    (top-* {p} {q} a b (below λ i le → vanish B (suc i) (s≤s le)) C)) (+-identityˡ _))

------------------------------------------------------------------------
-- Rows with degree bounds.

private
  variable m d : ℕ

total : Vec ℕ d → ℕ
total [] = 0
total (e ∷ es) = e ℕ.+ total es

-- Every entry of the i-th row has degree at most eᵢ.
RowsBelow : Vec (DP.Row m) d → Vec ℕ d → Set
RowsBelow [] [] = ⊤
RowsBelow (r ∷ rs) (e ∷ es) = (∀ j → Below (r j) (suc e)) × RowsBelow rs es

-- The leading-coefficient rows.
tops : Vec (DP.Row m) d → Vec ℕ d → Vec (DA.Row m) d
tops [] [] = []
tops (r ∷ rs) (e ∷ es) = (λ j → coeff (r j) e) ∷ tops rs es

term-below : ∀ (rs : Vec (DP.Row m) d) es → RowsBelow rs es → ∀ σ → Below (DP.term rs σ) (suc (total es))
term-below [] [] _ [] = below λ { (suc zero) _ → refl ; (suc (suc i)) _ → refl }
term-below (r ∷ rs) (e ∷ es) (b , bs) (a ∷ σ) = below-mono′ (below-* (b a) (term-below rs es bs σ))
  where
  below-mono′ : ∀ {p} → Below p (e ℕ.+ suc (total es)) → Below p (suc (total (e ∷ es)))
  below-mono′ B = below λ i le → vanish B i (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-suc e (total es))) le)

term-top : ∀ (rs : Vec (DP.Row m) d) es → RowsBelow rs es → ∀ σ → coeff (DP.term rs σ) (total es) ≡ DA.term (tops rs es) σ
term-top [] [] _ [] = refl
term-top (r ∷ rs) (e ∷ es) (b , bs) (a ∷ σ) = trans (top-* e (total es) (b a) (term-below rs es bs σ))
  (cong (coeff (r a) e *_) (term-top rs es bs σ))

------------------------------------------------------------------------
-- Taking a coefficient commutes with sums.

coeff-sum : ∀ {n} (g : Fin n → Poly) k → coeff (sumP g) k ≡ sumA (λ i → coeff (g i) k)
coeff-sum {zero} g k = refl
coeff-sum {suc n} g k = trans (coeff-+ (g fzero) (sumP (g ∘ fsuc)) k) (cong (coeff (g fzero) k +_) (coeff-sum (g ∘ fsuc) k))

coeff-box : ∀ {d} (F : Vec (Fin m) d → Poly) k → coeff (DP.box F) k ≡ DA.box (λ σ → coeff (F σ) k)
coeff-box {d = zero} F k = refl
coeff-box {d = suc d} F k = trans (coeff-sum (λ a → DP.box (λ v → F (a ∷ v))) k)
  (sumA-cong (λ a → coeff-box (λ v → F (a ∷ v)) k))

-- A coefficient of a signed product.
coeff-signed : ∀ {d} (σ : Vec (Fin m) d) t k → coeff (εP σ *ₚ t) k ≡ εA σ * coeff t k
coeff-signed σ t k = trans (at (*-congˡ t (≈-sym (H.ε-hom σ))) k)
  (trans (at (*-comm (const (εA σ)) t) k) (trans (at (*-const t (εA σ)) k) (coeff-· (εA σ) t k)))

------------------------------------------------------------------------
-- The determinant.

D-top : ∀ (rs : Vec (DP.Row m) d) es → RowsBelow rs es → coeff (DP.D rs) (total es) ≡ DA.D (tops rs es)
D-top {d = d} rs es bs = trans (coeff-box {d = d} _ (total es))
  (DA.box-cong {d = d} λ σ → trans (coeff-signed σ (DP.term rs σ) (total es)) (cong (εA σ *_) (term-top rs es bs σ)))

D-below : ∀ (rs : Vec (DP.Row m) d) es → RowsBelow rs es → Below (DP.D rs) (suc (total es))
D-below {d = d} rs es bs = below λ k le → trans (coeff-box {d = d} _ k)
  (DA.box-vanishes {d = d} _ λ σ → trans (coeff-signed σ (DP.term rs σ) k)
    (trans (cong (εA σ *_) (vanish (term-below rs es bs σ) k le)) (zeroʳ _)))

module _ {n} (B : Fin n → DP.Row n) (ρ : Fin n → ℕ) (bounded : ∀ i j → Below (B i j) (suc (ρ i))) where
  private
    bounds : ∀ {k} (B′ : Fin k → DP.Row n) (ρ′ : Fin k → ℕ) → (∀ i j → Below (B′ i j) (suc (ρ′ i))) →
      RowsBelow (tabulate B′) (tabulate ρ′)
    bounds {zero} B′ ρ′ h = _
    bounds {suc k} B′ ρ′ h = h fzero , bounds (B′ ∘ fsuc) (ρ′ ∘ fsuc) (h ∘ fsuc)

    tops-tab : ∀ {k} (B′ : Fin k → DP.Row n) (ρ′ : Fin k → ℕ) →
      tops (tabulate B′) (tabulate ρ′) ≡ tabulate (λ i j → coeff (B′ i j) (ρ′ i))
    tops-tab {zero} B′ ρ′ = refl
    tops-tab {suc k} B′ ρ′ = cong (_ ∷_) (tops-tab (B′ ∘ fsuc) (ρ′ ∘ fsuc))

  -- The leading-coefficient matrix.
  leading-matrix : Fin n → DA.Row n
  leading-matrix i j = coeff (B i j) (ρ i)

  -- deg det B ≤ Σ ρᵢ.
  det-below : Below (DP.det B) (suc (total (tabulate ρ)))
  det-below = D-below (tabulate B) (tabulate ρ) (bounds B ρ bounded)

  -- The coefficient of x^{Σρᵢ} in det B is det L.
  det-top : coeff (DP.det B) (total (tabulate ρ)) ≡ DA.det leading-matrix
  det-top = trans (D-top (tabulate B) (tabulate ρ) (bounds B ρ bounded)) (cong DA.D (tops-tab B ρ))
