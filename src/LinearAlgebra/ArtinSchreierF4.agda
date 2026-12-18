{-# OPTIONS --safe --without-K #-}
-- Executable regression: Artin–Schreier for 𝔽₂ ⊂ 𝔽₄.
--
-- 𝔽₄ = 𝔽₂(ω), ω² = ω + 1, on Fin 4 with a + bω ↦ a + 2b. The field laws
-- are decided by exhaustive evaluation. Tr(x) = x + x², so Tr 1 = 0 and
-- Tr ω = 1; Φ − id is x ↦ x² + x, with matrix D = [[0,1],[0,0]] in the
-- basis (1, ω), and T = [0, 1]. The solutions of x² + x = 1 are ω, ω + 1.
module LinearAlgebra.ArtinSchreierF4 where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Product.Base using (_,_; ∃; proj₁)
open import Data.Empty using (⊥-elim)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; isEquivalence)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
import Freyd.F2 as F2
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)

K : Set
K = Fin 4

pattern k0 = zero
pattern k1 = suc zero
pattern kω = suc (suc zero)
pattern kω+1 = suc (suc (suc zero))

infixl 6 _+₄_
infixl 7 _*₄_
_+₄_ _*₄_ : K → K → K
k0 +₄ y = y
k1 +₄ k0 = k1
k1 +₄ k1 = k0
k1 +₄ kω = kω+1
k1 +₄ kω+1 = kω
kω +₄ k0 = kω
kω +₄ k1 = kω+1
kω +₄ kω = k0
kω +₄ kω+1 = k1
kω+1 +₄ k0 = kω+1
kω+1 +₄ k1 = kω
kω+1 +₄ kω = k1
kω+1 +₄ kω+1 = k0

k0 *₄ y = k0
k1 *₄ y = y
kω *₄ k0 = k0
kω *₄ k1 = kω
kω *₄ kω = kω+1
kω *₄ kω+1 = k1
kω+1 *₄ k0 = k0
kω+1 *₄ k1 = kω+1
kω+1 *₄ kω = k1
kω+1 *₄ kω+1 = kω

-₄_ : K → K
-₄ x = x

private
  law1 : (f g : K → K) → {True (all? λ x → f x ≟ g x)} → ∀ x → f x ≡ g x
  law1 f g {w} = toWitness w
  law2 : (f g : K → K → K) → {True (all? λ x → all? λ y → f x y ≟ g x y)} → ∀ x y → f x y ≡ g x y
  law2 f g {w} = toWitness w
  law3 : (f g : K → K → K → K) → {True (all? λ x → all? λ y → all? λ z → f x y z ≟ g x y z)}
    → ∀ x y z → f x y z ≡ g x y z
  law3 f g {w} = toWitness w

isField₄ : IsCommutativeRing _≡_ _+₄_ _*₄_ -₄_ k0 k1
isField₄ = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _+₄_ }
                                 ; assoc = law3 (λ x y z → (x +₄ y) +₄ z) (λ x y z → x +₄ (y +₄ z)) }
          ; identity = (λ x → refl) , law1 (λ x → x +₄ k0) (λ x → x) }
        ; inverse = law1 (λ x → x +₄ x) (λ _ → k0) , law1 (λ x → x +₄ x) (λ _ → k0)
        ; ⁻¹-cong = λ { refl → refl } }
      ; comm = law2 _+₄_ (λ x y → y +₄ x) }
    ; *-cong = cong₂ _*₄_
    ; *-assoc = law3 (λ x y z → (x *₄ y) *₄ z) (λ x y z → x *₄ (y *₄ z))
    ; *-identity = (λ x → refl) , law1 (λ x → x *₄ k1) (λ x → x)
    ; distrib = law3 (λ x y z → x *₄ (y +₄ z)) (λ x y z → x *₄ y +₄ x *₄ z)
              , law3 (λ x y z → (y +₄ z) *₄ x) (λ x y z → y *₄ x +₄ z *₄ x) }
  ; *-comm = law2 _*₄_ (λ x y → y *₄ x) }

inverse₄ : ∀ x → x ≢ k0 → ∃ λ y → x *₄ y ≡ k1
inverse₄ k0 ne = ⊥-elim (ne refl)
inverse₄ k1 _ = k1 , refl
inverse₄ kω _ = kω+1 , refl
inverse₄ kω+1 _ = kω , refl

embed : F2.F → K
embed F2.o = k0
embed F2.i = k1

enc : F2.F → F2.F → K
enc F2.o F2.o = k0
enc F2.i F2.o = k1
enc F2.o F2.i = kω
enc F2.i F2.i = kω+1

coord : K → Fin 2 → F2.F
coord k0 _ = F2.o
coord k1 zero = F2.i
coord k1 (suc _) = F2.o
coord kω zero = F2.o
coord kω (suc _) = F2.i
coord kω+1 _ = F2.i

basis : Fin 2 → K
basis zero = k1
basis (suc _) = kω

private
  enc-coord : ∀ x → enc (coord x zero) (coord x (suc zero)) ≡ x
  enc-coord k0 = refl
  enc-coord k1 = refl
  enc-coord kω = refl
  enc-coord kω+1 = refl

  all2 = F2.all2

  pick : F2.F → F2.F → Fin 2 → F2.F
  pick a b zero = a
  pick a b (suc _) = b

  coord-enc : ∀ a b i → coord (enc a b) i ≡ pick a b i
  coord-enc F2.o F2.o zero = refl
  coord-enc F2.o F2.o (suc zero) = refl
  coord-enc F2.i F2.o zero = refl
  coord-enc F2.i F2.o (suc zero) = refl
  coord-enc F2.o F2.i zero = refl
  coord-enc F2.o F2.i (suc zero) = refl
  coord-enc F2.i F2.i zero = refl
  coord-enc F2.i F2.i (suc zero) = refl

  enc-add : ∀ a b c e → enc (a F2.⊕ c) (b F2.⊕ e) ≡ enc a b +₄ enc c e
  enc-add = all2 _ (all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl)))
                   (all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl)))

  enc-scale : ∀ a b c → enc (a F2.⊗ b) (a F2.⊗ c) ≡ embed a *₄ enc b c
  enc-scale = all2 _ (all2 _ (all2 _ refl refl) (all2 _ refl refl)) (all2 _ (all2 _ refl refl) (all2 _ refl refl))

extension : Extension 2 2 4
extension = record
  { card-K = refl
  ; _+F_ = F2._⊕_ ; _*F_ = F2._⊗_ ; -F_ = F2.⊖_ ; zeroF = F2.o ; oneF = F2.i
  ; field-F = F2.isField ; inverse-F = F2.inverse ; nontrivial-F = F2.nontrivial
  ; _+K_ = _+₄_ ; _*K_ = _*₄_ ; -K_ = -₄_ ; zeroK = k0 ; oneK = k1
  ; field-K = isField₄ ; inverse-K = inverse₄ ; nontrivial-K = λ ()
  ; embed = embed
  ; embed-injective = λ { {F2.o} {F2.o} _ → refl ; {F2.i} {F2.i} _ → refl ; {F2.o} {F2.i} () ; {F2.i} {F2.o} () }
  ; embed-zero = refl ; embed-one = refl
  ; embed-add = all2 _ (all2 _ refl refl) (all2 _ refl refl)
  ; embed-mul = all2 _ (all2 _ refl refl) (all2 _ refl refl)
  ; basis = basis
  ; coordinates = coord
  ; expand = λ v → enc (v zero) (v (suc zero))
  ; expand-coordinates = enc-coord
  ; coordinates-expand = λ v → λ { zero → coord-enc (v zero) (v (suc zero)) zero
                                ; (suc zero) → coord-enc (v zero) (v (suc zero)) (suc zero) }
  ; coordinates-injective = λ {x} {y} h → trans (sym (enc-coord x)) (trans (cong₂ enc (h zero) (h (suc zero))) (enc-coord y))
  ; expand-add = λ u v → enc-add (u zero) (u (suc zero)) (v zero) (v (suc zero))
  ; expand-scale = λ a v → enc-scale a (v zero) (v (suc zero))
  ; basis-coordinate = λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl }
  }

characteristic : Characteristic extension
characteristic = record { p = 2 ; k = 1 ; prime = from-yes (prime? 2) ; card-F = refl ; char = refl }

open import LinearAlgebra.FrobeniusTrace extension characteristic using (Tr)
open import LinearAlgebra.TraceSurjective extension characteristic using (tr; tr-surjective)
open import LinearAlgebra.ArtinSchreier extension characteristic using (δ; solve; θ; module Fibre)
open import LinearAlgebra.ArtinSchreierMatrix extension characteristic using (D; T)
open import LinearAlgebra.FrobeniusFixedField extension using (fixed-preimage)

-- Tr 1 = 1 + 1 = d·1 = 0, yet the trace is onto.
trace-one : Tr 2 k1 ≡ k0
trace-one = refl

trace-ω : tr kω ≡ F2.i
trace-ω = refl

trace-zero : tr k0 ≡ F2.o
trace-zero = refl

trace-ω+1 : tr kω+1 ≡ F2.i
trace-ω+1 = refl

-- Φ − id is x ↦ x² + x.
difference-ω : δ kω ≡ k1
difference-ω = refl

difference-one : δ k1 ≡ k0
difference-one = refl

-- The element θ with Tr θ = 1 found by search.
theta : θ ≡ kω
theta = refl

-- The explicit solution of x² + x = 1: S = Tr₀(1)·θ + Tr₁(1)·θ² = ω² = ω + 1,
-- and x = −S = ω + 1.
solution : proj₁ (solve k1 refl) ≡ kω+1
solution = refl

-- The fibre over 1 is {ω, ω + 1}, indexed by 𝔽₂.
module F1 = Fibre k1 kω refl
fibre-o : F1.to F2.o ≡ kω
fibre-o = refl

fibre-i : F1.to F2.i ≡ kω+1
fibre-i = refl

-- Fixed points of x ↦ x² are 0 and 1.
fixed-one : proj₁ (fixed-preimage k1 refl) ≡ F2.i
fixed-one = refl

-- Coordinate matrices: D = [[0,1],[0,0]], T = [0,1].
D-00 : D zero zero ≡ F2.o
D-00 = refl

D-01 : D zero (suc zero) ≡ F2.i
D-01 = refl

D-10 : D (suc zero) zero ≡ F2.o
D-10 = refl

D-11 : D (suc zero) (suc zero) ≡ F2.o
D-11 = refl

T-0 : T zero zero ≡ F2.o
T-0 = refl

T-1 : T zero (suc zero) ≡ F2.i
T-1 = refl
