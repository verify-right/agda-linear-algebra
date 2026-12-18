{-# OPTIONS --safe --without-K #-}
-- A finite injection into a decidable set of at most q elements is a bijection.
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; length)
import Data.List.Relation.Unary.AllPairs as AP using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FiniteImageBound {A : Set} {q : ℕ}
  (_≟_ : DecidableEquality A)
  (embed : Fin q → A)
  (embed-injective : ∀ {i j} → embed i ≡ embed j → i ≡ j)
  (Root : A → Set)
  (embedded-root : ∀ i → Root (embed i))
  (root-bound : ∀ (xs : List A) → AP.AllPairs _≢_ xs → All Root xs → length xs ≤ q)
  where

open import Data.Nat.Base using (zero; suc; _+_; _≤_)
open import Data.Nat.Properties as ℕP using (1+n≰n; +-suc; +-identityʳ)
open import Data.Fin.Properties using (any?)
open import Data.List.Base using ([]; _∷_; _++_; tabulate; length)
open import Data.List.Properties using (length-tabulate; length-++)
open import Data.List.Relation.Unary.All using ([]; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥; ⊥-elim)

private
  enumeration : List A
  enumeration = tabulate embed

  enumerated-distinct : AllPairs _≢_ enumeration
  enumerated-distinct = AllPairsP.tabulate⁺ λ {i} {j} e →
    λ equal → e (embed-injective equal)

  length-enumeration : length enumeration ≡ q
  length-enumeration = length-tabulate embed

  enlarged-length : ∀ x → length (enumeration ++ (x ∷ [])) ≡ suc q
  enlarged-length x = trans (length-++ enumeration)
    (trans (cong (_+ 1) length-enumeration)
      (trans (ℕP.+-suc q zero) (cong suc (ℕP.+-identityʳ q))))

  enlarged-distinct : ∀ x → (∀ i → x ≢ embed i) → AllPairs _≢_ (enumeration ++ (x ∷ []))
  enlarged-distinct x absent = AllPairsP.++⁺ enumerated-distinct (AP._∷_ [] AP.[]) cross
    where
    cross : All (λ a → All (λ b → a ≢ b) (x ∷ [])) enumeration
    cross = AllP.tabulate⁺ λ i → (λ equal → absent i (sym equal)) ∷ []

  enlarged-roots : ∀ x → Root x → All Root (enumeration ++ (x ∷ []))
  enlarged-roots x root = AllP.++⁺ (AllP.tabulate⁺ embedded-root) (root ∷ [])

  no-extra-root : ∀ x → Root x → (∀ i → x ≢ embed i) → ⊥
  no-extra-root x root absent = ℕP.1+n≰n {n = q}
    (subst (_≤ q) (enlarged-length x) le)
    where
    le : length (enumeration ++ (x ∷ [])) ≤ q
    le = root-bound (enumeration ++ (x ∷ []))
      (enlarged-distinct x absent) (enlarged-roots x root)

image-preimage : ∀ x → Root x → Σ (Fin q) λ i → embed i ≡ x
image-preimage x root with any? (λ i → x ≟ embed i)
... | yes (i , equal) = i , sym equal
... | no absent = ⊥-elim (no-extra-root x root λ i equal → absent (i , equal))

-- The equivalence is stated on values. Equality of proof witnesses is not
-- needed, so this interface works with --without-K.
record FixedImageEquivalence : Set where
  field
    to       : Fin q → Σ A Root
    from     : Σ A Root → Fin q
    from-to  : ∀ i → from (to i) ≡ i
    to-from  : ∀ z → embed (from z) ≡ proj₁ z
open FixedImageEquivalence public

fixed-image-equivalence : FixedImageEquivalence
fixed-image-equivalence = record
  { to = λ i → embed i , embedded-root i
  ; from = λ z → proj₁ (image-preimage (proj₁ z) (proj₂ z))
  ; from-to = λ i → embed-injective (to-from-value (embed i , embedded-root i))
  ; to-from = to-from-value
  }
  where
  to-from-value : ∀ z → embed (proj₁ (image-preimage (proj₁ z) (proj₂ z))) ≡ proj₁ z
  to-from-value z = proj₂ (image-preimage (proj₁ z) (proj₂ z))
