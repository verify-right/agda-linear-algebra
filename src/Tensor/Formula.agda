{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Formula {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Tensor.Finite R
open import Tensor.Decomposition R

-- Indices count binary additions and multiplications, including the
-- initial zero of each sum and the terminal one of each product.
data Expr (X : Set) : ℕ → ℕ → Set c where
  lit : Carrier → Expr X 0 0
  var : X → Expr X 0 0
  add : ∀ {a b d e} → Expr X a b → Expr X d e → Expr X (suc (a N.+ d)) (b N.+ e)
  mul : ∀ {a b d e} → Expr X a b → Expr X d e → Expr X (a N.+ d) (suc (b N.+ e))

run : ∀ {X a b} → Expr X a b → (X → Carrier) → Carrier
run (lit k) ρ = k
run (var i) ρ = ρ i
run (add f g) ρ = run f ρ + run g ρ
run (mul f g) ρ = run f ρ * run g ρ

total : ∀ {X a b n} → (Fin n → Expr X a b) → Expr X (n N.* suc a) (n N.* b)
total {n = zero} f = lit 0#
total {n = suc n} f = add (f F.zero) (total (λ i → f (F.suc i)))

total-law : ∀ {X a b n} (f : Fin n → Expr X a b) ρ →
  run (total f) ρ ≈ sum (λ i → run (f i) ρ)
total-law {n = zero} f ρ = refl
total-law {n = suc n} f ρ = +-cong refl (total-law (λ i → f (F.suc i)) ρ)

inputs : Shape → Set
inputs [] = ⊥
inputs (d ∷ ds) = Fin d ⊎ inputs ds

adds mults : Shape → ℕ
adds [] = 0
adds (d ∷ ds) = (d N.* 1) N.+ adds ds
mults [] = 0
mults (d ∷ ds) = suc ((d N.* 1) N.+ mults ds)

term : ∀ {ds X} → (inputs ds → X) → Pure ds → Expr X (adds ds) (mults ds)
term ι [] = lit 1#
term ι (u ∷ us) = mul (total (λ i → mul (var (ι (inj₁ i))) (lit (u i))))
  (term (λ i → ι (inj₂ i)) us)

ones : Shape → Shape
ones [] = []
ones (_ ∷ ds) = 1 ∷ ones ds

point : ∀ ds → Index (ones ds)
point [] = tt
point (_ ∷ ds) = F.zero , point ds

rows : ∀ ds → (inputs ds → Carrier) → Maps (ones ds) ds
rows [] ρ = []
rows (d ∷ ds) ρ = (λ _ i → ρ (inj₁ i)) ∷ rows ds (λ i → ρ (inj₂ i))

term-law : ∀ {ds X} (ι : inputs ds → X) (u : Pure ds) ρ →
  run (term ι u) ρ ≈ value (transform (rows ds (λ i → ρ (ι i))) u) (point ds)
term-law ι [] ρ = refl
term-law ι (u ∷ us) ρ = *-cong
  (total-law (λ i → mul (var (ι (inj₁ i))) (lit (u i))) ρ)
  (term-law (λ i → ι (inj₂ i)) us ρ)

module Compile {ds r} {T : Tensor ds} (D : Exact T r) where
  open Exact D
  formula : Expr (inputs ds) (r N.* suc (adds ds)) (r N.* mults ds)
  formula = total (λ i → term (λ x → x) (terms i))

  correct : ∀ ρ → run formula ρ ≈ act (rows ds ρ) T (point ds)
  correct ρ = trans (total-law (λ i → term (λ x → x) (terms i)) ρ)
    (trans (sum-cong-≋ (λ i → term-law (λ x → x) (terms i) ρ))
      (trans (act-law (rows ds ρ) terms (point ds))
        (act-cong (≋ᵐ-refl {As = rows ds ρ}) sound (point ds))))
