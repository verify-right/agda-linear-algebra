{-# OPTIONS --safe --without-K #-}
-- Content of the symbolic minors of A diag(w_e x_e) Bᵗ (the part of PT-2 that does not need a free polynomial ring).
--
-- Setting. P is a commutative ring, A, B : d × k matrices over P, w : Fin k → P, and x : Fin k → P is a family of elements,
-- to be read as indeterminates. For rows I and columns J (words of length j) the j-minor of G(x) = A diag(w_e x_e) Bᵗ is
--     minor_{I,J} G(x) = Σ_K x^K · c_{I,J}(K),   x^K = ∏_b x_{K_b},   c_{I,J}(K) = w^K · minor_{I,K} A · minor_{J,K} B
-- (`symbolic-minor`, weighted Cauchy–Binet for arbitrary minors; K runs over the increasing words, `Σinc`). In
-- P = R[x_e] the c_{I,J}(K) are the coefficients of the squarefree monomials x^K, so the content of the symbolic minors is
-- the Bézout gcd of the family c_{I,J}(K) over all I, J, K.
-- Results proved here.
--   `symbolic-minor`       the expansion above, for every x;
--   `divides-minor`        a common divisor of the c_{I,J}(K) (K increasing) divides every specialization minor_{I,J} G(x);
--   `coefficient-content`  for fixed K: if g_A, g_B are Bézout gcds of the row minors minor_{I,K} A, minor_{J,K} B, then
--                          w^K · g_A · g_B is a Bézout gcd of (c_{I,J}(K))_{I,J}  (`Arithmetic.PairedContent.bezout-product` with weight);
--   `bezout-union`         a Bézout gcd G of the contents g_K, each a Bézout gcd of a_K, is a Bézout gcd of all a_K(j);
--   `content-of-coefficients` the two combined: G is a Bézout gcd of c_{I,J}(K) over all (K, I, J) when G is a Bézout gcd of
--                          the w^K g_A(K) g_B(K).
-- The coefficient extraction in R[x₀,…,x_{k−1}] (the coefficient of x^K in minor_{I,J} is c_{I,J}(K) for increasing K, and the
-- content of the symbolic minors is the gcd above) is `Arithmetic.SymbolicMinorCoefficient`. The specialization minors at x = 1
-- can have a larger gcd than the c_{I,J}(K) (a sum of terms can have a larger gcd than its terms), so only `divides-minor` holds there.
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology (paired torsion content); minors of products by
-- Cauchy–Binet (Gantmacher, Theory of Matrices, I §2).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SymbolicMinorContent {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR hiding (zero)
open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂; Σ-syntax)
open import Data.Vec.Base using (Vec; allFin; lookup; map)
open import Data.Vec.Properties using (lookup-allFin)
open import Relation.Nullary using (yes; no; does)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Matrix.Base semiring using (Matrix; _·_; sum; sum-cong-≋)
open import Matrix.Determinant CR using (det; det-cong; det-column-scale; ∏; box; box-cong; box-scale)
open import Matrix.Determinant.Sign CR using (Increasing; increasing?)
open import Matrix.CauchyBinet CR using (increasing-weight)
open import Matrix.Compound CR using (Word; minor; Σinc; Σinc-cong; minor-det; minor-product; minor-transpose)
open import Polynomial.IntegerSolver CR using (solve; _:=_; _:*_; _:+_)
open import Arithmetic.PairedContent CR using (weighted; BezoutGcd; BezoutGcd₂; _∣_; bezout-product)

private variable d k j : ℕ

------------------------------------------------------------------------
-- Weighted Cauchy–Binet for arbitrary minors

private
  ∏-* : ∀ {n} (a b : Fin n → Carrier) → ∏ (λ i → a i * b i) ≈ ∏ a * ∏ b
  ∏-* {ℕ.zero} a b = sym (*-identityˡ 1#)
  ∏-* {ℕ.suc n} a b = trans (*-cong refl (∏-* (λ i → a (Fin.suc i)) (λ i → b (Fin.suc i))))
    (solve 4 (λ a0 b0 pa pb → (a0 :* b0) :* (pa :* pb) := (a0 :* pa) :* (b0 :* pb)) refl _ _ _ _)

  -- minor_{I,K}(A diag w) = minor_{I,K}(A) · ∏_b w_{K_b}
  minor-column-scale : (A : Matrix d k) (w : Fin k → Carrier) (I : Word d j) (K : Word k j) →
    minor (λ i l → A i l * w l) I K ≈ minor A I K * ∏ (λ b → w (lookup K b))
  minor-column-scale A w I K = trans (minor-det (λ i l → A i l * w l) I K)
    (trans (det-column-scale (λ b → w (lookup K b)) (λ a b → A (lookup I a) (lookup K b)))
      (*-cong (sym (minor-det A I K)) refl))

-- The coefficient of x^K in the (I,J)-minor of A diag(w x) Bᵗ.
coef : (A B : Matrix d k) (w : Fin k → Carrier) (I J : Word d j) (K : Word k j) → Carrier
coef A B w I J K = (minor A I K * ∏ (λ b → w (lookup K b))) * minor B J K

-- Weighted Cauchy–Binet for the (I,J)-minor.
minor-weighted : (A B : Matrix d k) (w : Fin k → Carrier) (I J : Word d j) →
  minor (weighted A B w) I J ≈ Σinc (λ K → (minor A I K * ∏ (λ b → w (lookup K b))) * minor B J K)
minor-weighted A B w I J = trans (minor-product (λ i l → A i l * w l) (λ l i → B i l) I J)
  (Σinc-cong (λ K → *-cong (minor-column-scale A w I K) (minor-transpose B J K)))

-- Symbolic minors: the coefficient of x^K is `coef`.
symbolic-minor : (A B : Matrix d k) (w x : Fin k → Carrier) (I J : Word d j) →
  minor (weighted A B (λ e → w e * x e)) I J ≈ Σinc (λ K → ∏ (λ b → x (lookup K b)) * coef A B w I J K)
symbolic-minor A B w x I J = trans (minor-weighted A B (λ e → w e * x e) I J) (Σinc-cong term)
  where
  term : ∀ K → (minor A I K * ∏ (λ b → w (lookup K b) * x (lookup K b))) * minor B J K
             ≈ ∏ (λ b → x (lookup K b)) * coef A B w I J K
  term K = trans (*-cong (*-cong refl (∏-* (λ b → w (lookup K b)) (λ b → x (lookup K b)))) refl)
    (solve 4 (λ m pw px n → (m :* (pw :* px)) :* n := px :* ((m :* pw) :* n)) refl _ _ _ _)

------------------------------------------------------------------------
-- A common divisor of the coefficients divides every specialization

private
  Σinc-term : ∀ {D} {F : Word k j → Carrier} → (∀ K → Increasing 0 K → D ∣ (F K)) → ∀ K →
              Σ[ q ∈ Carrier ] D * q ≈ increasing-weight K * F K
  Σinc-term {D = D} {F} h K with increasing? 0 K
  ... | yes inc = proj₁ (h K inc) , trans (proj₂ (h K inc)) (sym (*-identityˡ _))
  ... | no _ = 0# , trans (zeroʳ D) (sym (zeroˡ _))

Σinc-divisible : ∀ {D} {F : Word k j → Carrier} → (∀ K → Increasing 0 K → D ∣ (F K)) → D ∣ (Σinc F)
Σinc-divisible {k = k} {j = j} {D} {F} h = box {m = k} {d = j} (λ K → proj₁ (Σinc-term h K)) , (begin
  D * box {m = k} {d = j} (λ K → proj₁ (Σinc-term h K))
    ≈⟨ sym (box-scale {m = k} {d = j} D (λ K → proj₁ (Σinc-term h K))) ⟩
  box {m = k} {d = j} (λ K → D * proj₁ (Σinc-term h K))
    ≈⟨ box-cong {m = k} {d = j} (λ K → proj₂ (Σinc-term h K)) ⟩
  Σinc F ∎)

divides-minor : (A B : Matrix d k) (w x : Fin k → Carrier) (I J : Word d j) (D : Carrier) →
  (∀ K → Increasing 0 K → D ∣ (coef A B w I J K)) → D ∣ (minor (weighted A B (λ e → w e * x e)) I J)
divides-minor A B w x I J D h = q , trans e (sym (symbolic-minor A B w x I J))
  where
  term : ∀ K → Increasing 0 K → D ∣ (∏ (λ b → x (lookup K b)) * coef A B w I J K)
  term K inc = ∏ (λ b → x (lookup K b)) * proj₁ (h K inc) ,
    trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm D _) refl) (trans (*-assoc _ _ _) (*-cong refl (proj₂ (h K inc)))))
  q = proj₁ (Σinc-divisible term)
  e = proj₂ (Σinc-divisible term)

------------------------------------------------------------------------
-- Bézout contents of the coefficients

-- Scaling a family by u scales its Bézout gcd by u.
bezout₂-scale : ∀ {p q g} {a a′ : Fin p → Fin q → Carrier} (u : Carrier) → BezoutGcd₂ g a →
  (∀ r s → u * a r s ≈ a′ r s) → BezoutGcd₂ (u * g) a′
bezout₂-scale {g = g} {a} {a′} u G e = record
  { divides = λ r s → let (v , ev) = BezoutGcd₂.divides G r s in
      v , trans (trans (*-assoc u g v) (*-cong refl ev)) (e r s)
  ; coeff = BezoutGcd₂.coeff G
  ; combo = begin
      u * g
        ≈⟨ *-cong refl (BezoutGcd₂.combo G) ⟩
      u * sum (λ r → sum (λ s → y r s * a r s))
        ≈⟨ *-distribˡ-sum u (λ r → sum (λ s → y r s * a r s)) ⟩
      sum (λ r → u * sum (λ s → y r s * a r s))
        ≈⟨ sum-cong-≋ (λ r → *-distribˡ-sum u (λ s → y r s * a r s)) ⟩
      sum (λ r → sum (λ s → u * (y r s * a r s)))
        ≈⟨ sum-cong-≋ (λ r → sum-cong-≋ (λ s → trans (solve 3 (λ u y a → u :* (y :* a) := y :* (u :* a)) refl u (y r s) (a r s))
                                                       (*-cong refl (e r s)))) ⟩
      sum (λ r → sum (λ s → y r s * a′ r s)) ∎
  }
  where y = BezoutGcd₂.coeff G

-- For fixed K, the content of the coefficients c_{I,J}(K) over all rows I = ρ r and columns J = σ s.
coefficient-content : ∀ {p q gA gB} (A B : Matrix d k) (w : Fin k → Carrier) (ρ : Fin p → Word d j) (σ : Fin q → Word d j)
  (K : Word k j) → BezoutGcd gA (λ r → minor A (ρ r) K) → BezoutGcd gB (λ s → minor B (σ s) K) →
  BezoutGcd₂ (∏ (λ b → w (lookup K b)) * (gA * gB)) (λ r s → coef A B w (ρ r) (σ s) K)
coefficient-content A B w ρ σ K GA GB = bezout₂-scale (∏ (λ b → w (lookup K b))) (bezout-product GA GB)
  (λ r s → solve 3 (λ pw m n → pw :* (m :* n) := (m :* pw) :* n) refl _ _ _)

-- Bézout gcds of three-index families.
record BezoutGcd₃ {m p q} (g : Carrier) (a : Fin m → Fin p → Fin q → Carrier) : Set (c ⊔ ℓ) where
  field
    divides : ∀ K r s → g ∣ a K r s
    coeff   : Fin m → Fin p → Fin q → Carrier
    combo   : g ≈ sum (λ K → sum (λ r → sum (λ s → coeff K r s * a K r s)))

-- The gcd of the contents g_K of the families a_K is the content of the union.
bezout-union : ∀ {m p q G} {g : Fin m → Carrier} {a : Fin m → Fin p → Fin q → Carrier} →
  BezoutGcd G g → (∀ K → BezoutGcd₂ (g K) (a K)) → BezoutGcd₃ G a
bezout-union {G = G} {g} {a} Γ H = record
  { divides = λ K r s → let (u , eu) = BezoutGcd.divides Γ K ; (v , ev) = BezoutGcd₂.divides (H K) r s in
      u * v , trans (sym (*-assoc G u v)) (trans (*-cong eu refl) ev)
  ; coeff = λ K r s → y K * BezoutGcd₂.coeff (H K) r s
  ; combo = begin
      G
        ≈⟨ BezoutGcd.combo Γ ⟩
      sum (λ K → y K * g K)
        ≈⟨ sum-cong-≋ (λ K → *-cong refl (BezoutGcd₂.combo (H K))) ⟩
      sum (λ K → y K * sum (λ r → sum (λ s → BezoutGcd₂.coeff (H K) r s * a K r s)))
        ≈⟨ sum-cong-≋ (λ K → trans (*-distribˡ-sum (y K) (λ r → sum (λ s → z K r s * a K r s)))
                                       (sum-cong-≋ (λ r → *-distribˡ-sum (y K) (λ s → z K r s * a K r s)))) ⟩
      sum (λ K → sum (λ r → sum (λ s → y K * (BezoutGcd₂.coeff (H K) r s * a K r s))))
        ≈⟨ sum-cong-≋ (λ K → sum-cong-≋ (λ r → sum-cong-≋ (λ s → sym (*-assoc (y K) (z K r s) (a K r s))))) ⟩
      sum (λ K → sum (λ r → sum (λ s → (y K * BezoutGcd₂.coeff (H K) r s) * a K r s))) ∎
  }
  where
  y = BezoutGcd.coeff Γ
  z = λ K → BezoutGcd₂.coeff (H K)

-- Content of all coefficients c_{I,J}(K), K = κ m: G is the Bézout gcd of the w^K g_A(K) g_B(K).
content-of-coefficients : ∀ {m p q G} {gA gB : Fin m → Carrier} (A B : Matrix d k) (w : Fin k → Carrier)
  (ρ : Fin p → Word d j) (σ : Fin q → Word d j) (κ : Fin m → Word k j) →
  (∀ K → BezoutGcd (gA K) (λ r → minor A (ρ r) (κ K))) → (∀ K → BezoutGcd (gB K) (λ s → minor B (σ s) (κ K))) →
  BezoutGcd G (λ K → ∏ (λ b → w (lookup (κ K) b)) * (gA K * gB K)) →
  BezoutGcd₃ G (λ K r s → coef A B w (ρ r) (σ s) (κ K))
content-of-coefficients A B w ρ σ κ GA GB Γ = bezout-union Γ (λ K → coefficient-content A B w ρ σ (κ K) (GA K) (GB K))
