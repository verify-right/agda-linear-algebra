{-# OPTIONS --safe --without-K #-}
-- One-variable duality data and its tensor product.
-- `Data m` bundles what the equality half of the multiplicity-code duality needs in one variable (indices Fin m):
--   J (jets of monomials) with right inverse N, weights M and Hankel matrix H with  H = Jᵀ·(M·J)   (`Factor`),
--   a degree δ : Fin m → ℕ and threshold T, a matrix R vanishing unless δ e + δ f = T, K = H·R lower-triangular for δ with
--   injective diagonal blocks and a right inverse G, and H vanishing at levels δ e + δ f < T (`Hvan`).
-- `_⊗D_` is the data of the product of two variables (index Fin (m₁·m₂), degree δ₁ + δ₂, threshold T₁ + T₂), and `⨂` the data of
-- a list of variables, so different variables may carry different node sets and multiplicities.
open import Algebra.Bundles using (CommutativeRing)
import Level
module LinearAlgebra.PairingData {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroʳ; zeroˡ; *-identityˡ; +-identityʳ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ; ≋-sym; ≋-trans; ≋-refl; ·-cong; delta-left)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; ⊗-cong; transpose; mixed-product; identity)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import LinearAlgebra.LevelTriangularPower R using (⊗level; ⊗-triangular; ⊗-diag)
open import LinearAlgebra.TensorPairing R using (Factor; ⊗-factor; swap-middle; Vanishing; ⊗-vanishing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; remQuot)
import Data.Fin.Base as Fin
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡

record Data (m : ℕ) : Set (c Level.⊔ ℓr) where
  field
    J N M H K G Rm : Matrix m m
    δ : Fin m → ℕ
    T : ℕ
    fac : Factor J M H
    JN : J · N ≋ I
    KR : K ≋ H · Rm
    KG : K · G ≋ I
    tK : Triangular K δ
    dK : ∀ L → DiagonalInjective K δ L
    Rsp : ∀ e f → δ e ℕ.+ δ f ≡.≢ T → Rm e f ≈ 0#
    Hvan : Vanishing H δ T

open Data public

private
  -- (A⊗B)(C⊗D) ≋ I when AC ≋ I and BD ≋ I.
  ⊗-inverse : ∀ {m₁ m₂} {A C : Matrix m₁ m₁} {B D : Matrix m₂ m₂} → A · C ≋ I → B · D ≋ I → (A ⊗ B) · (C ⊗ D) ≋ I
  ⊗-inverse {m₁} {m₂} {A} {C} {B} {D} ac bd = ≋-trans {m = m₁ ℕ.* m₂} {n = m₁ ℕ.* m₂} (mixed-product A B C D)
    (≋-trans {m = m₁ ℕ.* m₂} {n = m₁ ℕ.* m₂} (⊗-cong {m₁} {m₁} {m₂} {m₂} {A · C} {I} {B · D} {I} ac bd) (identity {m₁} {m₂}))

  ⊗-sparse : ∀ {m₁ m₂} {R₁ : Matrix m₁ m₁} {R₂ : Matrix m₂ m₂} {δ₁ δ₂ T₁ T₂} →
    (∀ e f → δ₁ e ℕ.+ δ₁ f ≡.≢ T₁ → R₁ e f ≈ 0#) → (∀ e f → δ₂ e ℕ.+ δ₂ f ≡.≢ T₂ → R₂ e f ≈ 0#) →
    ∀ x y → ⊗level δ₁ δ₂ x ℕ.+ ⊗level δ₁ δ₂ y ≡.≢ T₁ ℕ.+ T₂ → (R₁ ⊗ R₂) x y ≈ 0#
  ⊗-sparse {m₁} {m₂} {R₁} {R₂} {δ₁} {δ₂} {T₁} {T₂} s₁ s₂ x y ne = by (δ₁ i ℕ.+ δ₁ j NP.≟ T₁)
    where
    i = proj₁ (remQuot {m₁} m₂ x)
    k = proj₂ (remQuot {m₁} m₂ x)
    j = proj₁ (remQuot {m₁} m₂ y)
    l = proj₂ (remQuot {m₁} m₂ y)
    by : Dec (δ₁ i ℕ.+ δ₁ j ≡.≡ T₁) → R₁ i j * R₂ k l ≈ 0#
    by (no ¬e) = trans (*-cong (s₁ i j ¬e) refl) (zeroˡ _)
    by (yes e) = trans (*-cong refl (s₂ k l (λ e′ → ne (≡.trans (swap-middle (δ₁ i) (δ₂ k) (δ₁ j) (δ₂ l)) (≡.cong₂ ℕ._+_ e e′))))) (zeroʳ _)

infixr 7 _⊗D_
_⊗D_ : ∀ {m₁ m₂} → Data m₁ → Data m₂ → Data (m₁ ℕ.* m₂)
_⊗D_ {m₁} {m₂} A B = record
  { J = J A ⊗ J B ; N = N A ⊗ N B ; M = M A ⊗ M B ; H = H A ⊗ H B ; K = K A ⊗ K B ; G = G A ⊗ G B ; Rm = Rm A ⊗ Rm B
  ; δ = ⊗level (δ A) (δ B) ; T = T A ℕ.+ T B
  ; fac = ⊗-factor {m₁} {m₁} {m₂} {m₂} {J A} {M A} {H A} {J B} {M B} {H B} (fac A) (fac B)
  ; JN = ⊗-inverse {m₁} {m₂} {J A} {N A} {J B} {N B} (JN A) (JN B)
  ; KR = ≋-trans {m = m₁ ℕ.* m₂} {n = m₁ ℕ.* m₂} (⊗-cong {m₁} {m₁} {m₂} {m₂} {K A} {H A · Rm A} {K B} {H B · Rm B} (KR A) (KR B))
      (≋-sym {m₁ ℕ.* m₂} {m₁ ℕ.* m₂} (mixed-product (H A) (H B) (Rm A) (Rm B)))
  ; KG = ⊗-inverse {m₁} {m₂} {K A} {G A} {K B} {G B} (KG A) (KG B)
  ; tK = ⊗-triangular (δ A) (δ B) (K A) (K B) (tK A) (tK B)
  ; dK = λ L → ⊗-diag (δ A) (δ B) (K A) (K B) (tK A) (tK B) (suc L) (λ L′ _ → dK A L′) (λ L′ _ → dK B L′) L (NP.n<1+n L)
  ; Rsp = ⊗-sparse {m₁} {m₂} {Rm A} {Rm B} {δ A} {δ B} {T A} {T B} (Rsp A) (Rsp B)
  ; Hvan = ⊗-vanishing {m₁} {m₂} {H A} {H B} {δ A} {δ B} {T A} {T B} (Hvan A) (Hvan B)
  }

-- The empty product of variables: one point.
unit : Data 1
unit = record
  { J = I ; N = I ; M = I ; H = I ; K = I ; G = I ; Rm = I ; δ = λ _ → 0 ; T = 0
  ; fac = λ { Fin.zero Fin.zero → sym (trans (+-identityʳ _) (trans (*-cong refl (trans (+-identityʳ _) (*-identityˡ _))) (*-identityˡ _))) }
  ; JN = λ { Fin.zero Fin.zero → trans (+-identityʳ _) (*-identityˡ _) }
  ; KR = λ { Fin.zero Fin.zero → sym (trans (+-identityʳ _) (*-identityˡ _)) }
  ; KG = λ { Fin.zero Fin.zero → trans (+-identityʳ _) (*-identityˡ _) }
  ; tK = λ r q ()
  ; dK = λ L w off rows → λ { Fin.zero → by L w off rows (0 NP.≟ L) }
  ; Rsp = λ e f ne → ⊥-elim (ne ≡.refl)
  ; Hvan = λ e f ()
  }
  where
  by : ∀ L (w : Fin 1 → Carrier) → (∀ q → 0 ≡.≢ L → w q ≈ 0#) → (∀ r → 0 ≡.≡ L → sum {1} (λ q → I r q * w q) ≈ 0#) → Dec (0 ≡.≡ L) → w Fin.zero ≈ 0#
  by L w off rows (no ne) = off Fin.zero ne
  by L w off rows (yes eq) = trans (sym (*-identityˡ _)) (trans (sym (+-identityʳ _)) (rows Fin.zero eq))

-- Lists of variables: the dimension of the product is the product of the dimensions.
data DList : ℕ → Set (c Level.⊔ ℓr) where
  []  : DList 1
  _∷_ : ∀ {m p} → Data m → DList p → DList (m ℕ.* p)

⨂ : ∀ {q} → DList q → Data q
⨂ [] = unit
⨂ (A ∷ As) = A ⊗D ⨂ As

-- n copies of one variable.
replicateD : ∀ {m} n → Data m → DList (m ℕ.^ n)
replicateD zero A = []
replicateD (suc n) A = A ∷ replicateD n A
