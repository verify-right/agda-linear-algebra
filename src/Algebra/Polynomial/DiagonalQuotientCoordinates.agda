{-# OPTIONS --safe --without-K #-}
-- Coordinates on K[X]^m modulo a diagonal matrix.
--
-- Congruence modulo diag(d₀, …, d_{m−1}) is componentwise (`Matrix.QuotientDiagonal`), so
--   K[X]^m / diag(d)·K[X]^m ≅ K[X]/(d₀) ⊕ … ⊕ K[X]/(d_{m−1}).
-- `columns` concatenates coordinate systems of the summands: if K[X]/(dᵢ) ≅ K^{ℓᵢ}, the quotient is K^{ℓ₀ + … + ℓ_{m−1}}.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7; S. Lang, Linear Algebra, 3rd ed., Ch. V §3.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.Polynomial.DiagonalQuotientCoordinates {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Sum.Base using ([_,_]′; inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality as P
open CommutativeRing K using (Carrier; _≈_; _+_; _*_; refl; sym; trans; reflexive) renaming (+-cong to +ᴷ-cong; *-cong to *ᴷ-cong)
open import Polynomial.ListRing K
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix; _≋_; O)
open import Matrix.QuotientRelation polyRing using (Col; _⊞_)
import Algebra.CoordinateSystem K zero? inv nz1 as CS
open import Algebra.Polynomial.QuotientCoordinates K zero? inv nz1 using (Mod) renaming (Sys to Sys₁)
private module PR = CommutativeRing polyRing

-- The K-action on columns.
infixr 7 _⋆_
_⋆_ : ∀ {m} → Carrier → Col m → Col m
(a ⋆ v) i j = a · v i j

-- Coordinate systems on Col m.
SysC : ∀ m {r} → Rel (Col m) r → ℕ → Set _
SysC m = CS.Sys {V = Col m} _≋_ _⊞_ O _⋆_ (λ i j → PR.+-identityˡ _)

module _ {m : ℕ} where
  open CS {V = Col m} _≋_ _⊞_ O _⋆_ (λ i j → PR.+-identityˡ _) public using () renaming (relabel to relabelC; pullback to pullbackC)

-- Componentwise congruence: vᵢ ≡ wᵢ mod dᵢ.
Diag : ∀ {m} → (Fin m → Poly) → Col m → Col m → Set (c ⊔ ℓ)
Diag d v w = ∀ i → Mod (d i) (v i Fin.zero) (w i Fin.zero)

total : ∀ {m} → (Fin m → ℕ) → ℕ
total {zero} len = 0
total {suc m} len = len Fin.zero ℕ.+ total (λ i → len (Fin.suc i))

private
  -- Eliminate an index of Fin (a + b) through its two halves.
  split-elim : ∀ {a b} {p} (Q : Fin (a ℕ.+ b) → Set p) → (∀ t → Q (t ↑ˡ b)) → (∀ t → Q (a ↑ʳ t)) → ∀ s → Q s
  split-elim {a} {b} Q l r s = P.subst Q (join-splitAt a b s) (go (splitAt a s))
    where
    go : ∀ x → Q (Fin.join a b x)
    go (inj₁ t) = l t
    go (inj₂ t) = r t

  tail : ∀ {m} → Col (suc m) → Col m
  tail v i j = v (Fin.suc i) j

-- The direct sum of coordinate systems of the summands.
columns : ∀ {m} (d : Fin m → Poly) (len : Fin m → ℕ) → (∀ i → Sys₁ (Mod (d i)) (len i)) → SysC m (Diag d) (total len)
columns {zero} d len S = record
  { coord = λ _ () ; rel-≋ = λ _ () ; iff⇒ = λ _ () ; iff⇐ = λ _ () ; add = λ _ _ () ; hom = λ _ _ ()
  ; onto = λ y → O , λ () }
columns {suc m} d len S = record
  { coord = coord
  ; rel-≋ = λ e → λ { Fin.zero → S₀.rel-≋ (e Fin.zero Fin.zero) ; (Fin.suc i) → R.rel-≋ (λ i′ j → e (Fin.suc i′) j) i }
  ; iff⇒ = λ {v} {w} r → split-elim (λ s → coord v s ≈ coord w s)
      (λ t → lift-l v w (S₀.iff⇒ (r Fin.zero) t)) (λ t → lift-r v w (R.iff⇒ (λ i → r (Fin.suc i)) t))
  ; iff⇐ = λ {v} {w} h → λ
      { Fin.zero → S₀.iff⇐ λ t → trans (sym (reflexive (coord-l v t))) (trans (h (t ↑ˡ T)) (reflexive (coord-l w t)))
      ; (Fin.suc i) → R.iff⇐ (λ t → trans (sym (reflexive (coord-r v t))) (trans (h (ℓ₀ ↑ʳ t)) (reflexive (coord-r w t)))) i }
  ; add = λ v w → split-elim (λ s → coord (v ⊞ w) s ≈ coord v s + coord w s)
      (λ t → trans (reflexive (coord-l (v ⊞ w) t)) (trans (S₀.add (v Fin.zero Fin.zero) (w Fin.zero Fin.zero) t)
        (sym (+ᴷ-cong (reflexive (coord-l v t)) (reflexive (coord-l w t))))))
      (λ t → trans (reflexive (coord-r (v ⊞ w) t)) (trans (R.add (tail v) (tail w) t)
        (sym (+ᴷ-cong (reflexive (coord-r v t)) (reflexive (coord-r w t))))))
  ; hom = λ v a → split-elim (λ s → coord (a ⋆ v) s ≈ a * coord v s)
      (λ t → trans (reflexive (coord-l (a ⋆ v) t)) (trans (S₀.hom (v Fin.zero Fin.zero) a t) (*ᴷ-cong refl (sym (reflexive (coord-l v t))))))
      (λ t → trans (reflexive (coord-r (a ⋆ v) t)) (trans (R.hom (tail v) a t) (*ᴷ-cong refl (sym (reflexive (coord-r v t))))))
  ; onto = λ y → let v₀ = proj₁ (S₀.onto (λ t → y (t ↑ˡ T))) ; vᵣ = proj₁ (R.onto (λ t → y (ℓ₀ ↑ʳ t)))
                     v : Col (suc m)
                     v = λ { Fin.zero j → v₀ ; (Fin.suc i) j → vᵣ i j }
                 in v , split-elim (λ s → coord v s ≈ y s)
                      (λ t → trans (reflexive (coord-l v t)) (proj₂ (S₀.onto (λ t → y (t ↑ˡ T))) t))
                      (λ t → trans (reflexive (coord-r v t)) (proj₂ (R.onto (λ t → y (ℓ₀ ↑ʳ t))) t))
  }
  where
  ℓ₀ = len Fin.zero
  T = total (λ i → len (Fin.suc i))
  module S₀ = Sys₁ (S Fin.zero)
  module R = CS.Sys {V = Col m} _≋_ _⊞_ O _⋆_ (λ i j → PR.+-identityˡ _) (columns (λ i → d (Fin.suc i)) (λ i → len (Fin.suc i)) (λ i → S (Fin.suc i)))
  coord : Col (suc m) → Fin (ℓ₀ ℕ.+ T) → Carrier
  coord v s = [ S₀.coord (v Fin.zero Fin.zero) , R.coord (tail v) ]′ (splitAt ℓ₀ s)
  coord-l : ∀ v t → coord v (t ↑ˡ T) P.≡ S₀.coord (v Fin.zero Fin.zero) t
  coord-l v t = P.cong [ S₀.coord (v Fin.zero Fin.zero) , R.coord (tail v) ]′ (splitAt-↑ˡ ℓ₀ t T)
  coord-r : ∀ v t → coord v (ℓ₀ ↑ʳ t) P.≡ R.coord (tail v) t
  coord-r v t = P.cong [ S₀.coord (v Fin.zero Fin.zero) , R.coord (tail v) ]′ (splitAt-↑ʳ ℓ₀ T t)
  lift-l : ∀ v w {t} → S₀.coord (v Fin.zero Fin.zero) t ≈ S₀.coord (w Fin.zero Fin.zero) t → coord v (t ↑ˡ T) ≈ coord w (t ↑ˡ T)
  lift-l v w {t} e = trans (reflexive (coord-l v t)) (trans e (sym (reflexive (coord-l w t))))
  lift-r : ∀ v w {t} → R.coord (tail v) t ≈ R.coord (tail w) t → coord v (ℓ₀ ↑ʳ t) ≈ coord w (ℓ₀ ↑ʳ t)
  lift-r v w {t} e = trans (reflexive (coord-r v t)) (trans e (sym (reflexive (coord-r w t))))
