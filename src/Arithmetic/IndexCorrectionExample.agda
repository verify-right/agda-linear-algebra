{-# OPTIONS --safe --without-K #-}
-- A(x,y) = (2x,3y), B(x,y) = 5y. The kernel correction is computed
-- from the three coset enumerations.
module Arithmetic.IndexCorrectionExample where

open import Algebra.Bundles using (AbelianGroup)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Algebra.Construct.DirectProduct using (abelianGroup)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; uncurry)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.ScalarImage using (rep; module Residue)
open import Group.ExactIndex using (Order; order)
import Group.IndexSequence
open import Arithmetic.IndexCorrection 0 (from-yes (prime? 2)) using (module Indices; local-length)

private
  G = Z.+-0-abelianGroup
  P = abelianGroup G G
  module G = AbelianGroup G
  module P = AbelianGroup P

  A : GroupHomomorphism P.rawGroup P.rawGroup
  A = record
    { ⟦_⟧ = λ { (x , y) → + 2 * x , + 3 * y }
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ { (e , f) → cong (+ 2 *_) e , cong (+ 3 *_) f } }
          ; homo = λ { (x , y) (z , w) → Z.*-distribˡ-+ (+ 2) x z , Z.*-distribˡ-+ (+ 3) y w } }
        ; ε-homo = refl , refl }
      ; ⁻¹-homo = λ { (x , y) → sym (Z.neg-distribʳ-* (+ 2) x) , sym (Z.neg-distribʳ-* (+ 3) y) } }
    }

  B : GroupHomomorphism P.rawGroup G.rawGroup
  B = record
    { ⟦_⟧ = λ z → + 5 * proj₂ z
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ e → cong (+ 5 *_) (proj₂ e) }
          ; homo = λ z w → Z.*-distribˡ-+ (+ 5) (proj₂ z) (proj₂ w) }
        ; ε-homo = refl }
      ; ⁻¹-homo = λ z → sym (Z.neg-distribʳ-* (+ 5) (proj₂ z)) }
    }

  module Seq = Group.IndexSequence P.group P G A B
  module Law = Indices P.group P G A B

  source : Order Seq.Source.quotient 6
  source = order pair cover unique
    where
    pair : Fin 6 → P.Carrier
    pair k = uncurry (λ i j → rep i , rep j) (remQuot {2} 3 k)

    cover : ∀ z → ∃ λ i → z Seq.Source.∼ pair i
    cover (x , y) = let i , a , e = Residue.cover 2 x
                        j , b , f = Residue.cover 3 y
                    in combine i j , (a , b) ,
                      trans e (cong (λ w → + 2 * a + rep (proj₁ w)) (sym (remQuot-combine i j))) ,
                      trans f (cong (λ w → + 3 * b + rep (proj₂ w)) (sym (remQuot-combine i j)))

    unique : ∀ i j → pair i Seq.Source.∼ pair j → i ≡ j
    unique i j ((a , b) , e , f) = trans (sym (combine-remQuot {2} 3 i))
      (trans (cong₂ combine
        (Residue.unique 2 (proj₁ (remQuot {2} 3 i)) (proj₁ (remQuot {2} 3 j)) a e)
        (Residue.unique 3 (proj₂ (remQuot {2} 3 i)) (proj₂ (remQuot {2} 3 j)) b f))
        (combine-remQuot {2} 3 j))

  outer : Order Seq.Outer.quotient 5
  outer = order rep (λ x → let i , z , e = Residue.cover 5 x in i , (+ 0 , z) , e)
    (λ { i j ((_ , z) , e) → Residue.unique 5 i j z e })

  target : Order Seq.Target.quotient 15
  target = order rep cover unique
    where
    assoc : ∀ z → + 15 * z ≡ + 5 * (+ 3 * z)
    assoc = Z.*-assoc (+ 5) (+ 3)
    cover : ∀ x → ∃ λ (i : Fin 15) → x Seq.Target.∼ rep i
    cover x = let i , z , e = Residue.cover 15 x in
      i , (+ 0 , z) , trans e (cong (_+ rep i) (assoc z))
    unique : ∀ (i j : Fin 15) → rep i Seq.Target.∼ rep j → i ≡ j
    unique i j ((_ , z) , e) = Residue.unique 15 i j z
      (trans e (cong (_+ rep j) (sym (assoc z))))

kernel-index : Law.correction-index source target outer ≡ 2
kernel-index = refl

corrected : 15 Data.Nat.Base.* 2 ≡ 5 Data.Nat.Base.* 6
corrected = Law.index-law source target outer

local : local-length target Data.Nat.Base.+ local-length (Law.representatives source target outer)
  ≡ local-length outer Data.Nat.Base.+ local-length source
local = Law.length-law source target outer
