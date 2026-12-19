{-# OPTIONS --safe --without-K #-}
-- Coordinates on the quotient module R^m / M·R^m over R = K[X]/(Xⁿ).
--
-- Let U·M·V = D be the Smith form of a square matrix M over R (`Algebra.TruncatedSeriesSmith.smith`) with diagonal
-- dᵢ = Dᵢᵢ. Then v ≡ w modulo M exactly when the series U·v and U·w have the same first val dᵢ coefficients in
-- every component i. So the quotient module is K-linearly isomorphic to K^J with J = Σ_{i} Fin (val dᵢ), and
-- its K-dimension is Σᵢ val dᵢ. Proof: congruence is invariant under equivalence (`Matrix.QuotientRelation`),
-- componentwise for a diagonal matrix (`Matrix.QuotientDiagonal`), and R/(a) has coordinates the first val a
-- coefficients (`Polynomial.TruncatedQuotient`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; Σ; proj₁; proj₂; _×_)
open import Fin.SigmaSum using (total; flatten; unflatten; unflatten-flatten; flatten-unflatten)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.TruncatedSeriesLength {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (n : ℕ) where

open import Level using (_⊔_)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<; toℕ-injective)
import Relation.Binary.PropositionalEquality as P
open import Algebra.TruncatedSeriesSmith K zero? inv n using (R; smith)
open import Algebra.SmithShape R using (Result; off-diagonal)
open import Matrix.Base (CommutativeRing.semiring R)
open import Matrix.Equivalence R using (Equivalent; left-factor; left-invertible; inverse; right)
open import Matrix.QuotientRelation R
open import Matrix.QuotientDiagonal R
import Polynomial.ListRing K as B
open import Polynomial.TruncatedChain K zero? inv using (val; val≤)
open import Polynomial.TruncatedQuotient K zero? inv using (coords-⇒; coords-⇐)
open CommutativeRing K using () renaming (Carrier to Scalar; _≈_ to _≈ᴷ_; _+_ to _+ᴷ_)
import Data.Nat.Properties as NP
open import Polynomial.ListTruncated K using (low)
open CommutativeRing R using () renaming (_≈_ to _≈ᴿ_; _+_ to _+_; _*_ to _*_)

-- The polynomial with prescribed first coefficients.
fromFun : ∀ L → (Fin L → Scalar) → B.Poly
fromFun ℕ.zero f = []
fromFun (ℕ.suc L) f = f Fin.zero ∷ fromFun L (λ k → f (Fin.suc k))

coeff-fromFun : ∀ L (f : Fin L → Scalar) (k : Fin L) → B.coeff (fromFun L f) (toℕ k) ≈ᴷ f k
coeff-fromFun (ℕ.suc L) f Fin.zero = CommutativeRing.refl K
coeff-fromFun (ℕ.suc L) f (Fin.suc k) = coeff-fromFun L (λ k → f (Fin.suc k)) k

module _ {m : ℕ} (M : Matrix m m) where

  private
    S = smith M
    D = Result.D S
    E = Result.equivalent S
    U = left-factor E
    d : Fin m → _
    d i = D i i
    D≋diag : D ≋ diag d
    D≋diag = diagonal≋diag D (λ i j ne → off-diagonal (Result.normal S) i j (λ e → ne (toℕ-injective e)))

  -- The index set of the coordinates.
  Index : Set
  Index = Σ (Fin m) (λ i → Fin (val n (d i)))

  coord : Col m → Index → Scalar
  coord v (i , k) = B.coeff ((U · v) i Fin.zero) (toℕ k)

  coord-⇒ : ∀ {v w} → Cong M v w → ∀ j → coord v j ≈ᴷ coord w j
  coord-⇒ {v} {w} c (i , k) with cong-diag d (cong-resp D≋diag′ ≋-refl′ ≋-refl′ (cong-equivalent E c)) i
    where
      D≋diag′ : D ≋ diag d
      D≋diag′ = D≋diag
      ≋-refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
      ≋-refl′ _ _ = CommutativeRing.refl R
  ... | x , e = coords-⇒ n (d i) ((U · v) i Fin.zero) ((U · w) i Fin.zero) x e (toℕ k) (toℕ<n k)

  coord-⇐ : ∀ {v w} → (∀ j → coord v j ≈ᴷ coord w j) → Cong M v w
  coord-⇐ {v} {w} h = cong-equivalent⁻ E (cong-resp (≋-sym D≋diag) ≋-refl′ ≋-refl′ (diag-cong d step))
    where
      ≋-refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
      ≋-refl′ _ _ = CommutativeRing.refl R
      step : ∀ i → ∃ λ x → (U · v) i Fin.zero ≈ᴿ ((U · w) i Fin.zero) + d i * x
      step i = coords-⇐ n (d i) ((U · v) i Fin.zero) ((U · w) i Fin.zero)
        (λ k lt → P.subst (λ t → B.coeff ((U · v) i Fin.zero) t ≈ᴷ B.coeff ((U · w) i Fin.zero) t) (toℕ-fromℕ< lt) (h (i , fromℕ< lt)))

  coord-+ : ∀ v w j → coord (v ⊞ w) j ≈ᴷ (coord v j +ᴷ coord w j)
  coord-+ v w (i , k) = CommutativeRing.trans K
    (low (·-distribˡ U v w i Fin.zero) (toℕ k) (NP.<-≤-trans (toℕ<n k) (val≤ n (d i))))
    (B.coeff-+ ((U · v) i Fin.zero) ((U · w) i Fin.zero) (toℕ k))

  coord-onto : ∀ (y : Index → Scalar) → ∃ λ v → ∀ j → coord v j ≈ᴷ y j
  coord-onto y = v , λ { (i , k) → CommutativeRing.trans K
      (low (U·v≋p i Fin.zero) (toℕ k) (NP.<-≤-trans (toℕ<n k) (val≤ n (d i))))
      (coeff-fromFun (val n (d i)) (λ k′ → y (i , k′)) k) }
    where
      p : Col m
      p i _ = fromFun (val n (d i)) (λ k → y (i , k))
      v : Col m
      v = inverse (left-invertible E) · p
      U·v≋p : U · v ≋ p
      U·v≋p = ≋-trans (≋-sym (·-assoc U (inverse (left-invertible E)) p))
        (≋-trans (·-cong (right (left-invertible E)) (≋-refl′ {A = p})) (·-identityˡ p))
        where
          ≋-refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
          ≋-refl′ _ _ = CommutativeRing.refl R

  -- Scalar multiplication by c ∈ K, applied to every entry.
  infixl 7 _⊗_
  _⊗_ : Col m → Scalar → Col m
  (v ⊗ c) i j = v i j * B.const c

  private
    ⊗-linear : ∀ (v : Col m) c → U · (v ⊗ c) ≋ (U · v) ⊗ c
    ⊗-linear v c i Fin.zero = CommutativeRing.trans R
      (sum-cong-≋ {m} (λ l → CommutativeRing.sym R (CommutativeRing.*-assoc R (U i l) (v l Fin.zero) (B.const c))))
      (CommutativeRing.sym R (*-distribʳ-sum {m} (B.const c) (λ l → U i l * v l Fin.zero)))

  coord-⊗ : ∀ v c j → coord (v ⊗ c) j ≈ᴷ (CommutativeRing._*_ K c (coord v j))
  coord-⊗ v c (i , k) = CommutativeRing.trans K
    (low (⊗-linear v c i Fin.zero) (toℕ k) (NP.<-≤-trans (toℕ<n k) (val≤ n (d i))))
    (CommutativeRing.trans K (B.at (B.*-const ((U · v) i Fin.zero) c) (toℕ k)) (B.coeff-· c ((U · v) i Fin.zero) (toℕ k)))

  -- The number of coordinates: Σᵢ val dᵢ, with an explicit bijection `Index ↔ Fin length`.
  length : ℕ
  length = total m (λ i → val n (d i))

  index≃ : (∀ p → unflatten {m} (λ i → val n (d i)) (flatten (λ i → val n (d i)) p) P.≡ p)
         × (∀ x → flatten {m} (λ i → val n (d i)) (unflatten (λ i → val n (d i)) x) P.≡ x)
  index≃ = unflatten-flatten (λ i → val n (d i)) , flatten-unflatten (λ i → val n (d i))
