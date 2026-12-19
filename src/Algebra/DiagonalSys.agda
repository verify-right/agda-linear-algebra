{-# OPTIONS --safe --without-K #-}
-- Coordinates for a relation of diagonal type.
--
-- Suppose a relation `rel` on columns over R = K[X]/(Xⁿ) is characterized, after an invertible change of basis U, by a
-- generator gᵢ in each component: rel v w ⇔ ∀i ∃z, (U·v)ᵢ = (U·w)ᵢ + gᵢ·z. Then (U·v)ᵢ ↦ its first val gᵢ coefficients is
-- a coordinate system (`Algebra.CoordinateDimension.Sys`) of length Σᵢ val gᵢ. This is the construction of
-- `Algebra.TruncatedSeriesLength`, separated from the Smith form so that it applies to any generators gᵢ.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; Σ; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.DiagonalSys {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  (n : ℕ) where

open import Level using (_⊔_)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as P
import Polynomial.ListRing K as B
open import Polynomial.ListTruncated K using (_≈[_]_; low)
open import Algebra.TruncatedSeriesSmith K zero? inv n using (R)
open import Matrix.Base (CommutativeRing.semiring R)
open import Matrix.Equivalence R using (Invertible; inverse; right)
open import Matrix.QuotientRelation R using (Col; _⊞_; ·-distribˡ)
open import Polynomial.TruncatedChain K zero? inv using (val; val≤)
open import Polynomial.TruncatedQuotient K zero? inv using (coords-⇒; coords-⇐)
open import Fin.SigmaSum using (total; flatten; unflatten; unflatten-flatten; flatten-unflatten)
open import Algebra.TruncatedSeriesMap K zero? inv n using (_⊙_; mul-⊙)
open import Algebra.CoordinateDimension K zero? inv nz1 n using (Sys)
open CommutativeRing K using () renaming (Carrier to Scalar; _≈_ to _≈ᴷ_; _+_ to _+ᴷ_; _*_ to _*ᴷ_; refl to reflᴷ; trans to transᴷ)
open CommutativeRing R using () renaming (_≈_ to _≈ᴿ_; _+_ to _+_; _*_ to _*_)

-- The polynomial with prescribed first coefficients.
fromFun : ∀ L → (Fin L → Scalar) → B.Poly
fromFun ℕ.zero f = []
fromFun (ℕ.suc L) f = f Fin.zero ∷ fromFun L (λ k → f (Fin.suc k))

coeff-fromFun : ∀ L (f : Fin L → Scalar) (k : Fin L) → B.coeff (fromFun L f) (toℕ k) ≈ᴷ f k
coeff-fromFun (ℕ.suc L) f Fin.zero = reflᴷ
coeff-fromFun (ℕ.suc L) f (Fin.suc k) = coeff-fromFun L (λ k → f (Fin.suc k)) k

module _ {m : ℕ} (U : Matrix m m) (Ui : Invertible U) (g : Fin m → B.Poly)
  (rel : Col m → Col m → Set (c ⊔ ℓ))
  (rel-≋ : ∀ {v w} → v ≋ w → rel v w)
  (char⇒ : ∀ {v w} → rel v w → ∀ i → ∃ λ x → (U · v) i Fin.zero ≈ᴿ ((U · w) i Fin.zero) + g i * x)
  (char⇐ : ∀ {v w} → (∀ i → ∃ λ x → (U · v) i Fin.zero ≈ᴿ ((U · w) i Fin.zero) + g i * x) → rel v w)
  where

  gv : Fin m → ℕ
  gv i = val n (g i)

  Index : Set
  Index = Σ (Fin m) (λ i → Fin (gv i))

  coordP : Col m → Index → Scalar
  coordP v (i , κ) = B.coeff ((U · v) i Fin.zero) (toℕ κ)

  bound : ∀ (i : Fin m) (κ : Fin (gv i)) → toℕ κ ℕ.< n
  bound i κ = NP.<-≤-trans (toℕ<n κ) (val≤ n (g i))

  coordP-⇒ : ∀ {v w} → rel v w → ∀ p → coordP v p ≈ᴷ coordP w p
  coordP-⇒ {v} {w} r (i , κ) with char⇒ r i
  ... | x , e = coords-⇒ n (g i) ((U · v) i Fin.zero) ((U · w) i Fin.zero) x e (toℕ κ) (toℕ<n κ)

  coordP-⇐ : ∀ {v w} → (∀ p → coordP v p ≈ᴷ coordP w p) → rel v w
  coordP-⇐ {v} {w} h = char⇐ step
    where
    step : ∀ i → ∃ λ x → (U · v) i Fin.zero ≈ᴿ ((U · w) i Fin.zero) + g i * x
    step i = coords-⇐ n (g i) ((U · v) i Fin.zero) ((U · w) i Fin.zero)
      (λ k lt → P.subst (λ t → B.coeff ((U · v) i Fin.zero) t ≈ᴷ B.coeff ((U · w) i Fin.zero) t) (toℕ-fromℕ< lt) (h (i , fromℕ< lt)))

  coordP-+ : ∀ v w p → coordP (v ⊞ w) p ≈ᴷ (coordP v p +ᴷ coordP w p)
  coordP-+ v w (i , κ) = transᴷ (low (·-distribˡ U v w i Fin.zero) (toℕ κ) (bound i κ))
    (B.coeff-+ ((U · v) i Fin.zero) ((U · w) i Fin.zero) (toℕ κ))

  coordP-⊙ : ∀ v a p → coordP (v ⊙ a) p ≈ᴷ (a *ᴷ coordP v p)
  coordP-⊙ v a (i , κ) = transᴷ (low (mul-⊙ U v a i Fin.zero) (toℕ κ) (bound i κ))
    (transᴷ (B.at (B.*-const ((U · v) i Fin.zero) a) (toℕ κ)) (B.coeff-· a ((U · v) i Fin.zero) (toℕ κ)))

  coordP-onto : ∀ (y : Index → Scalar) → ∃ λ v → ∀ p → coordP v p ≈ᴷ y p
  coordP-onto y = v , λ { (i , κ) → transᴷ (low (U·v≋p i Fin.zero) (toℕ κ) (bound i κ)) (coeff-fromFun (gv i) (λ κ′ → y (i , κ′)) κ) }
    where
    pc : Col m
    pc i _ = fromFun (gv i) (λ κ → y (i , κ))
    v : Col m
    v = inverse Ui · pc
    U·v≋p : U · v ≋ pc
    U·v≋p = ≋-trans (≋-sym (·-assoc U (inverse Ui) pc)) (≋-trans (·-cong (right Ui) (λ _ _ → CommutativeRing.refl R)) (·-identityˡ pc))

  sys : Sys rel (total m gv)
  sys = record
    { coord = λ v s → coordP v (unflatten gv s)
    ; rel-≋ = rel-≋
    ; iff⇒ = λ r s → coordP-⇒ r (unflatten gv s)
    ; iff⇐ = λ {v} {w} h → coordP-⇐ (λ p → P.subst (λ q → coordP v q ≈ᴷ coordP w q) (unflatten-flatten gv p) (h (flatten gv p)))
    ; add = λ v w s → coordP-+ v w (unflatten gv s)
    ; hom = λ v a s → coordP-⊙ v a (unflatten gv s)
    ; onto = λ y → let r = coordP-onto (λ p → y (flatten gv p)) in
        proj₁ r , λ s → transᴷ (proj₂ r (unflatten gv s)) (P.subst (λ t → y (flatten gv (unflatten gv s)) ≈ᴷ y t) (flatten-unflatten gv s) reflᴷ)
    }
