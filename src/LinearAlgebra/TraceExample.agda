{-# OPTIONS --safe --without-K #-}
module LinearAlgebra.TraceExample where

import Data.Empty
open import Data.Fin.Base using (Fin; zero)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Freyd.F2 using (F; o; i; _⊗_; _⊕_; isField; inverse; nontrivial; all2)
import LinearAlgebra.CharacterIndependence as Characters
import LinearAlgebra.TraceGram as Gram
import LinearAlgebra.TraceDual as Trace
import LinearAlgebra.CyclicTrace as Cyclic
import LinearAlgebra.FiniteTrace as Finite

-- The two projections are distinct multiplicative characters.
private
  multiply : F × F → F × F → F × F
  multiply (a , b) (c , d) = a ⊗ c , b ⊗ d

  χ : Fin 2 → F × F → F
  χ o = proj₁
  χ i = proj₂

  module P = Characters.Family isField multiply (i , i) χ
    (λ { o → refl ; i → refl }) (λ { o _ _ → refl ; i _ _ → refl })

  apart : P.Separates o
  apart o ne = Data.Empty.⊥-elim (ne refl)
  apart i _ = (i , o) , i , refl

  mask = proj₁ (P.select o apart)

isolate-first : mask o ≡ i
isolate-first = refl

annihilate-second : mask i ≡ o
annihilate-second = refl

private
  id : F → F
  id x = x
  module T = Cyclic isField id refl refl (λ _ _ → refl) (λ _ _ → refl)
  module D = Trace isField id refl refl (λ _ _ → refl) (λ _ _ → refl) 0
  module G = Gram isField id refl refl (λ _ _ → refl) (λ _ _ → refl) 0
  module E = Finite isField inverse id refl refl (λ _ _ → refl) (λ _ _ → refl) 0

-- A period alone does not suffice in characteristic two.
period-two : ∀ x → T.pow 2 x ≡ x
period-two x = refl

zero-trace : ∀ x → T.tr 2 x ≡ o
zero-trace = all2 _ refl refl

private
  b : Fin 1 → F
  b _ = i

  unit : ∀ x → (i ⊗ x) ⊕ o ≡ x
  unit = all2 _ refl refl

  B : D.Spanning b
  B = record { coord = λ x _ → x ; scalar = λ _ _ → refl ; expand = unit }

  independent : G.Independent b
  independent u v _ _ eq zero = trans (sym (unit (u zero))) (trans eq (unit (v zero)))

  sep = T.Orbit.separate 0 inverse (λ ())
  module H = G.Basis (λ _ → refl) sep b B independent
  module Auto = E.Compute (λ ())

dual-one : H.dual zero ≡ i
dual-one = refl

inverse-one : H.inverse zero zero ≡ i
inverse-one = refl

detected : proj₁ (D.Pairing.witness sep (λ a → a ≟ o) i nontrivial) ≡ i
detected = refl

automatic : Auto.dual i ≡ i
automatic = refl

import LinearAlgebra.OrbitBasis as Orbit
private
  module O = Orbit isField inverse nontrivial id refl refl (λ _ _ → refl) (λ _ _ → refl) 0
  module K = O.Periodic.ExactOrder (λ _ → refl) (λ ())

computed-basis : K.basis zero ≡ i
computed-basis = refl

computed-dual : K.dual zero ≡ i
computed-dual = refl

computed-gram-inverse : K.inverse zero zero ≡ i
computed-gram-inverse = refl
