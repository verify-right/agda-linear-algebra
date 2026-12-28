{-# OPTIONS --safe --without-K #-}
-- Separation of a vector from a span by a linear functional.
--
-- Setting. K is a field (a commutative ring with decidable equality and inverses of nonzero elements), vectors are
-- functions Fin d → K, cs is a list of vectors and `dot φ v = Σₓ v(x)·φ(x)`.
-- Result (`separate`). For every list cs and vector v, either v is a linear combination of cs (`Comb cs v`), or there is a
-- functional φ that vanishes on every member of cs and satisfies φ(v) ≠ 0 (`Sep cs v`). This is the constructive form of
-- "the annihilator of a subspace separates points from it"; the dichotomy is the relative rank functional used for
-- three-leg extraction (Arithmetic.SingleColumnExtraction).
-- Proof, by induction on cs = c ∷ cs′. If c ∈ span cs′, the span does not change. Otherwise let ψ kill cs′ with ψ(c) ≠ 0,
-- put v′ = v − (ψ(v)/ψ(c))·c, so ψ(v′) = 0, and apply the induction hypothesis to v′ in cs′: either v′ ∈ span cs′, so
-- v ∈ span (c ∷ cs′); or φ″ kills cs′ with φ″(v′) ≠ 0, and φ = φ″ − (φ″(c)/ψ(c))·ψ kills cs′ and c with φ(v) = φ″(v′) ≠ 0.
-- This is Gaussian elimination in the form of Horn–Johnson, Matrix Analysis, 2nd ed., §0.7 (recalled, not re-verified).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.RankSeparation {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (all?; ¬∀⟶∃¬)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-‿distribˡ-*)
open import Matrix.Base semiring using (sum; sum-cong-≋; *-distribˡ-sum; sum-zero; delta-left; I)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CMSum

Vec : ℕ → Set
Vec d = Fin d → Carrier

-- v + s·w
ray : ∀ {d} → Vec d → Carrier → Vec d → Vec d
ray v s w x = v x + s * w x

dot : ∀ {d} → Vec d → Vec d → Carrier
dot {d} φ v = sum {d} (λ x → v x * φ x)

private
  -x*y≈-xy : ∀ x y → - x * y ≈ - (x * y)
  -x*y≈-xy x y = sym (-‿distribˡ-* x y)

  -- Σ (v + s·w)·g = Σ v·g + s·Σ w·g.
  affine-sum : ∀ {n} (v w g : Fin n → Carrier) s →
               sum {n} (λ y → (v y + s * w y) * g y) ≈ sum {n} (λ y → v y * g y) + s * sum {n} (λ y → w y * g y)
  affine-sum {n} v w g s = begin
    sum {n} (λ y → (v y + s * w y) * g y)
      ≈⟨ sum-cong-≋ {n} (λ y → trans (distribʳ (g y) (v y) (s * w y)) (+-cong refl (*-assoc s (w y) (g y)))) ⟩
    sum {n} (λ y → v y * g y + s * (w y * g y))
      ≈⟨ CMSum.∑-distrib-+ {n} (λ y → v y * g y) (λ y → s * (w y * g y)) ⟩
    sum {n} (λ y → v y * g y) + sum {n} (λ y → s * (w y * g y))
      ≈⟨ +-cong refl (sym (*-distribˡ-sum {n} s (λ y → w y * g y))) ⟩
    sum {n} (λ y → v y * g y) + s * sum {n} (λ y → w y * g y) ∎

  dot-sym : ∀ {d} (φ v : Vec d) → dot φ v ≈ dot v φ
  dot-sym {d} φ v = sum-cong-≋ {d} (λ x → *-comm (v x) (φ x))

  perm : ∀ e d q → (e * d) * q ≈ (q * d) * e
  perm e d q = begin
    (e * d) * q ≈⟨ *-assoc e d q ⟩
    e * (d * q) ≈⟨ *-cong refl (*-comm d q) ⟩
    e * (q * d) ≈⟨ sym (*-assoc e q d) ⟩
    (e * q) * d ≈⟨ *-cong (*-comm e q) refl ⟩
    (q * e) * d ≈⟨ *-assoc q e d ⟩
    q * (e * d) ≈⟨ *-cong refl (*-comm e d) ⟩
    q * (d * e) ≈⟨ sym (*-assoc q d e) ⟩
    (q * d) * e ∎

-- Linearity of dot in the vector and in the functional.
dot-ray : ∀ {d} (φ v w : Vec d) s → dot φ (ray v s w) ≈ dot φ v + s * dot φ w
dot-ray {d} φ v w s = affine-sum {d} v w φ s

dot-rayᶠ : ∀ {d} (φ ψ v : Vec d) s → dot (ray φ s ψ) v ≈ dot φ v + s * dot ψ v
dot-rayᶠ {d} φ ψ v s = begin
  dot (ray φ s ψ) v ≈⟨ dot-sym (ray φ s ψ) v ⟩
  dot v (ray φ s ψ) ≈⟨ affine-sum {d} φ ψ v s ⟩
  dot v φ + s * dot v ψ ≈⟨ +-cong (sym (dot-sym φ v)) (*-cong refl (sym (dot-sym ψ v))) ⟩
  dot φ v + s * dot ψ v ∎

-- Linear combinations of a list: v ∈ span (c ∷ cs) iff v + a·c ∈ span cs for some a.
data Comb {d} : List (Vec d) → Vec d → Set ℓ where
  nil : ∀ {v} → (∀ x → v x ≈ 0#) → Comb [] v
  cons : ∀ {c cs v} a → Comb cs (ray v a c) → Comb (c ∷ cs) v

-- A functional vanishing on cs and nonzero on v.
Sep : ∀ {d} → List (Vec d) → Vec d → Set ℓ
Sep {d} cs v = Σ (Vec d) λ φ → All (λ c → dot φ c ≈ 0#) cs × ¬ (dot φ v ≈ 0#)

Comb-cong : ∀ {d} {cs : List (Vec d)} {v w} → (∀ x → v x ≈ w x) → Comb cs v → Comb cs w
Comb-cong e (nil z) = nil (λ x → trans (sym (e x)) (z x))
Comb-cong e (cons a h) = cons a (Comb-cong (λ x → +-cong (e x) refl) h)

Comb-ext : ∀ {d} {cs : List (Vec d)} {v} c → Comb cs v → Comb (c ∷ cs) v
Comb-ext c h = cons 0# (Comb-cong (λ x → sym (trans (+-cong refl (zeroˡ _)) (+-identityʳ _))) h)

-- A functional that vanishes on cs vanishes on its combinations.
kills-comb : ∀ {d} {cs : List (Vec d)} {v} (φ : Vec d) → All (λ c → dot φ c ≈ 0#) cs → Comb cs v → dot φ v ≈ 0#
kills-comb {d} φ [] (nil z) = trans (sum-cong-≋ {d} (λ x → trans (*-cong (z x) refl) (zeroˡ _))) (sum-zero d)
kills-comb {v = v} φ (k ∷ ks) (cons {c} a h) = begin
  dot φ v ≈⟨ sym (+-identityʳ _) ⟩
  dot φ v + 0# ≈⟨ +-cong refl (sym (trans (*-cong refl k) (zeroʳ a))) ⟩
  dot φ v + a * dot φ c ≈⟨ sym (dot-ray φ v c a) ⟩
  dot φ (ray v a c) ≈⟨ kills-comb φ ks h ⟩
  0# ∎

-- Coordinate functional.
coord : ∀ {d} (v : Vec d) x → dot (I x) v ≈ v x
coord {d} v x = trans (sum-cong-≋ {d} (λ y → *-comm (v y) (I x y))) (delta-left x v)

private
  all-ray : ∀ {d} {cs : List (Vec d)} {φ ψ : Vec d} s →
            All (λ c → dot φ c ≈ 0#) cs → All (λ c → dot ψ c ≈ 0#) cs → All (λ c → dot (ray φ s ψ) c ≈ 0#) cs
  all-ray s [] [] = []
  all-ray {φ = φ} {ψ} s (a ∷ as) (b ∷ bs) =
    trans (dot-rayᶠ φ ψ _ s) (trans (+-cong a (*-cong refl b)) (trans (+-cong refl (zeroʳ s)) (+-identityˡ 0#))) ∷ all-ray s as bs

  -- Case c ∈ span cs.
  in-span : ∀ {d} {cs : List (Vec d)} c v → Comb cs c → Comb cs v ⊎ Sep cs v → Comb (c ∷ cs) v ⊎ Sep (c ∷ cs) v
  in-span c v cc (inj₁ h) = inj₁ (Comb-ext c h)
  in-span c v cc (inj₂ (φ , ks , nv)) = inj₂ (φ , kills-comb φ ks cc ∷ ks , nv)

  -- Case ψ separates c from cs.
  out-span : ∀ {d} {cs : List (Vec d)} c v (ψ : Vec d) → All (λ c′ → dot ψ c′ ≈ 0#) cs → ¬ (dot ψ c ≈ 0#) →
             (∀ w → Comb cs w ⊎ Sep cs w) → Comb (c ∷ cs) v ⊎ Sep (c ∷ cs) v
  out-span {d} {cs} c v ψ kψ nψ rec with inv nψ
  ... | δ , ψcδ = go (rec v′)
    where
      a : Carrier
      a = - (dot ψ v * δ)
      v′ : Vec d
      v′ = ray v a c
      go : Comb cs v′ ⊎ Sep cs v′ → Comb (c ∷ cs) v ⊎ Sep (c ∷ cs) v
      go (inj₁ h) = inj₁ (cons a h)
      go (inj₂ (φ″ , k″ , n″)) = inj₂ (φ , allφ , nφ)
        where
          e q : Carrier
          e = dot φ″ c
          q = dot ψ v
          s : Carrier
          s = - (e * δ)
          φ : Vec d
          φ = ray φ″ s ψ
          allc : dot φ c ≈ 0#
          allc = begin
            dot φ c ≈⟨ dot-rayᶠ φ″ ψ c s ⟩
            e + s * dot ψ c ≈⟨ +-cong refl (-x*y≈-xy (e * δ) (dot ψ c)) ⟩
            e + - ((e * δ) * dot ψ c) ≈⟨ +-cong refl (-‿cong (trans (*-assoc e δ _) (trans (*-cong refl (*-comm δ _)) (trans (*-cong refl ψcδ) (*-identityʳ e))))) ⟩
            e + - e ≈⟨ -‿inverseʳ e ⟩
            0# ∎
          allφ : All (λ c′ → dot φ c′ ≈ 0#) (c ∷ cs)
          allφ = allc ∷ all-ray s k″ kψ
          nφ : ¬ (dot φ v ≈ 0#)
          nφ z = n″ (trans (sym eq) z)
            where
              -- φ(v) = φ″(v′): the two cross terms −(e·δ)·q and −(q·δ)·e agree.
              eq : dot φ v ≈ dot φ″ v′
              eq = begin
                dot φ v ≈⟨ dot-rayᶠ φ″ ψ v s ⟩
                dot φ″ v + s * q ≈⟨ +-cong refl (-x*y≈-xy (e * δ) q) ⟩
                dot φ″ v + - ((e * δ) * q) ≈⟨ +-cong refl (-‿cong (perm e δ q)) ⟩
                dot φ″ v + - ((q * δ) * e) ≈⟨ +-cong refl (sym (-x*y≈-xy (q * δ) e)) ⟩
                dot φ″ v + a * e ≈⟨ sym (dot-ray φ″ v c a) ⟩
                dot φ″ v′ ∎

-- Span or separating functional.
separate : ∀ {d} (cs : List (Vec d)) (v : Vec d) → Comb cs v ⊎ Sep cs v
separate {d} [] v with all? {n = d} (λ x → v x ≟ 0#)
... | yes z = inj₁ (nil z)
... | no nz with ¬∀⟶∃¬ d (λ x → v x ≈ 0#) (λ x → v x ≟ 0#) nz
...   | x , nx = inj₂ (I x , [] , λ e → nx (trans (sym (coord v x)) e))
separate (c ∷ cs) v with separate cs c
... | inj₁ cc = in-span c v cc (separate cs v)
... | inj₂ (ψ , kψ , nψ) = out-span c v ψ kψ nψ (separate cs)
