{-# OPTIONS --safe --without-K #-}
-- Square n × n matrices over a commutative ring form a (noncommutative) ring (`Mat n`), with the entrywise sum and
-- the product of `Matrix.Base`. Used with `Algebra.NoncommutativeSolver` for matrix identities.
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Data.Nat.Base using (ℕ)
module Matrix.SquareRing {c ℓ} (R : CommutativeRing c ℓ) (n : ℕ) where

open CommutativeRing R
open import Data.Product.Base using (_,_)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ·-assoc; ·-cong; delta-left; delta-right)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)

Mat : Ring c ℓ
Mat = record
  { Carrier = Matrix n n
  ; _≈_ = _≋_
  ; _+_ = λ A B i j → A i j + B i j
  ; _*_ = _·_
  ; -_ = λ A i j → - A i j
  ; 0# = λ _ _ → 0#
  ; 1# = I
  ; isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = λ _ _ → refl ; sym = λ e i j → sym (e i j) ; trans = λ e f i j → trans (e i j) (f i j) }
              ; ∙-cong = λ e f i j → +-cong (e i j) (f i j) }
            ; assoc = λ A B C i j → +-assoc _ _ _ }
          ; identity = (λ A i j → +-identityˡ _) , (λ A i j → +-identityʳ _) }
        ; inverse = (λ A i j → -‿inverseˡ _) , (λ A i j → -‿inverseʳ _)
        ; ⁻¹-cong = λ e i j → -‿cong (e i j) }
      ; comm = λ A B i j → +-comm _ _ }
    ; *-cong = λ e f → ·-cong e f
    ; *-assoc = ·-assoc
    ; *-identity = (λ A i j → delta-left i (λ l → A l j)) , (λ A i j → delta-right j (λ l → A i l))
    ; distrib = (λ A B C i j → trans (sum-cong-≋ {n} (λ l → distribˡ (A i l) (B l j) (C l j))) (∑-distrib-+ {n} _ _))
              , (λ A B C i j → trans (sum-cong-≋ {n} (λ l → distribʳ (A l j) (B i l) (C i l))) (∑-distrib-+ {n} _ _)) } }
