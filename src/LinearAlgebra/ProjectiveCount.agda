{-# OPTIONS --safe --without-K #-}
-- The lines of 𝔽_qⁿ.
--
-- A line is represented by its vector with leading nonzero coordinate 1 (`Line n`, `vector`). With
-- `lineCount q n` = Σ_{i<n} qⁱ:
--   `line-enumeration`: Line n ↔ Fin (lineCount q n);
--   `projective-count`: (q − 1)·lineCount q n = qⁿ − 1;
--   `lineCount-suc`:    lineCount q (n+1) = 1 + q·lineCount q n;
-- and over a field on Fin q,
--   `decompose`:  every nonzero v is c·vector l with c ≠ 0;
--   `unique`:     c and l are determined by v.
-- So the lines are the classes of nonzero vectors modulo scaling by 𝔽_q^×, and there are (qⁿ − 1)/(q − 1) of them.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 6 (finite projective spaces).
-- Related: Mathlib `Projectivization.card`,
-- https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/LinearAlgebra/Projectivization/Cardinality.lean.
module LinearAlgebra.ProjectiveCount where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_; +↔⊎)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Data.Vec.Properties using (∷-injectiveˡ; ∷-injectiveʳ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Sum.Function.Propositional using (_⊎-↔_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_)
open import Function.Bundles using (_↔_; mk↔ₛ′; Inverse)
open import Function.Properties.Inverse using (↔-trans)
open import Function.Construct.Symmetry using (↔-sym)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Structures using (IsCommutativeRing)
open import Counting.Finite using (vectors; module Finite)

-- Σ_{i<n} qⁱ.
lineCount : ℕ → ℕ → ℕ
lineCount q zero = 0
lineCount q (suc n) = q ^ n + lineCount q n

private
  shape : ∀ p x l → suc (p * (x + l)) ≡ p * x + suc (p * l)
  shape = solve-∀

  again : ∀ p x → p * x + x ≡ suc p * x
  again = solve-∀

  step : ∀ p l → suc (p * l) + l ≡ suc (suc p * l)
  step = solve-∀

suc-pred-lineCount : ∀ p n → suc (p * lineCount (suc p) n) ≡ suc p ^ n
suc-pred-lineCount p zero = cong suc (NP.*-zeroʳ p)
suc-pred-lineCount p (suc n) = trans (shape p (suc p ^ n) (lineCount (suc p) n))
  (trans (cong (p * suc p ^ n +_) (suc-pred-lineCount p n)) (again p (suc p ^ n)))

projective-count : ∀ p n → p * lineCount (suc p) n ≡ suc p ^ n ∸ 1
projective-count p n = cong (_∸ 1) (suc-pred-lineCount p n)

lineCount-suc : ∀ p n → lineCount (suc p) (suc n) ≡ suc (suc p * lineCount (suc p) n)
lineCount-suc p n = trans (cong (_+ lineCount (suc p) n) (sym (suc-pred-lineCount p n))) (step p _)

data Line (q : ℕ) : ℕ → Set where
  lead : ∀ {n} → Vec (Fin q) n → Line q (suc n)
  skip : ∀ {n} → Line q n → Line q (suc n)

private
  vectors-size : ∀ q n → Finite.size (vectors q n) ≡ q ^ n
  vectors-size q zero = refl
  vectors-size q (suc n) = cong (q *_) (vectors-size q n)

  tables : ∀ q n → Fin (q ^ n) ↔ Vec (Fin q) n
  tables q n rewrite sym (vectors-size q n) = Finite.enumerate (vectors q n)

  split : ∀ q n → Line q (suc n) ↔ (Vec (Fin q) n ⊎ Line q n)
  split q n = mk↔ₛ′ to from to-from from-to
    where
    to : Line q (suc n) → Vec (Fin q) n ⊎ Line q n
    to (lead w) = inj₁ w
    to (skip l) = inj₂ l
    from : Vec (Fin q) n ⊎ Line q n → Line q (suc n)
    from (inj₁ w) = lead w
    from (inj₂ l) = skip l
    to-from : ∀ x → to (from x) ≡ x
    to-from (inj₁ _) = refl
    to-from (inj₂ _) = refl
    from-to : ∀ l → from (to l) ≡ l
    from-to (lead _) = refl
    from-to (skip _) = refl

line-enumeration : ∀ q n → Line q n ↔ Fin (lineCount q n)
line-enumeration q zero = mk↔ₛ′ (λ ()) (λ ()) (λ ()) (λ ())
line-enumeration q (suc n) =
  ↔-trans (split q n) (↔-trans (↔-sym (tables q n) ⊎-↔ line-enumeration q n) (↔-sym +↔⊎))

module Over {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

  open IsCommutativeRing isField using (*-assoc; *-comm; *-identityˡ; *-identityʳ; zeroʳ)

  zeros : ∀ n → Vec (Fin q) n
  zeros n = replicate n 𝟘

  scale : ∀ {n} → Fin q → Vec (Fin q) n → Vec (Fin q) n
  scale c = map (c ⊗_)

  vector : ∀ {n} → Line q n → Vec (Fin q) n
  vector (lead w) = 𝟙 ∷ w
  vector (skip l) = 𝟘 ∷ vector l

  private
    scale-cancel : ∀ {n} a b → b ⊗ a ≡ 𝟙 → (w : Vec (Fin q) n) → scale a (scale b w) ≡ w
    scale-cancel a b e [] = refl
    scale-cancel a b e (x ∷ w) = cong₂ _∷_
      (trans (sym (*-assoc a b x)) (trans (cong (_⊗ x) (trans (*-comm a b) e)) (*-identityˡ x)))
      (scale-cancel a b e w)

    scale-injective : ∀ {n} c → c ≢ 𝟘 → (v w : Vec (Fin q) n) → scale c v ≡ scale c w → v ≡ w
    scale-injective c c≢0 v w e with inverse c c≢0
    ... | y , cy = trans (sym (scale-cancel y c cy v)) (trans (cong (scale y) e) (scale-cancel y c cy w))

  decompose : ∀ {n} (v : Vec (Fin q) n) → v ≢ zeros n →
    Σ (Fin q) λ c → Σ (Line q n) λ l → c ≢ 𝟘 × v ≡ scale c (vector l)
  decompose [] v≢0 = contradiction refl v≢0
  decompose {suc n} (x ∷ w) v≢0 with x ≟ 𝟘
  ... | yes refl with decompose w (λ e → v≢0 (cong (𝟘 ∷_) e))
  ...   | c , l , c≢0 , e = c , skip l , c≢0 , cong₂ _∷_ (sym (zeroʳ c)) e
  decompose {suc n} (x ∷ w) v≢0 | no x≢0 with inverse x x≢0
  ...   | y , xy = x , lead (scale y w) , x≢0 ,
    cong₂ _∷_ (sym (*-identityʳ x)) (sym (scale-cancel x y (trans (*-comm y x) xy) w))

  unique : ∀ {n} c d (l m : Line q n) → c ≢ 𝟘 → d ≢ 𝟘 →
    scale c (vector l) ≡ scale d (vector m) → c ≡ d × l ≡ m
  unique c d (lead v) (lead w) c≢0 d≢0 e
    with trans (sym (*-identityʳ c)) (trans (∷-injectiveˡ e) (*-identityʳ d))
  ... | refl = refl , cong lead (scale-injective c c≢0 v w (∷-injectiveʳ e))
  unique c d (lead v) (skip m) c≢0 d≢0 e =
    contradiction (trans (sym (*-identityʳ c)) (trans (∷-injectiveˡ e) (zeroʳ d))) c≢0
  unique c d (skip l) (lead w) c≢0 d≢0 e =
    contradiction (trans (sym (*-identityʳ d)) (trans (sym (∷-injectiveˡ e)) (zeroʳ c))) d≢0
  unique c d (skip l) (skip m) c≢0 d≢0 e with unique c d l m c≢0 d≢0 (∷-injectiveʳ e)
  ... | c≡d , l≡m = c≡d , cong skip l≡m

  vector-nonzero : ∀ {n} (l : Line q n) → vector l ≢ zeros n
  vector-nonzero (lead w) e = nontrivial (∷-injectiveˡ e)
  vector-nonzero (skip l) e = vector-nonzero l (∷-injectiveʳ e)
