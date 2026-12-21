{-# OPTIONS --safe --without-K #-}
-- Norm-Euclidean division in G = ℤ[φ].
--
-- For a, b ∈ G with b ≠ 0 put n = N b ≠ 0 (`norm-nonzero`, from the descent
-- of `Integer.SqrtFive`), t = a·b̄ and choose integers q₀, q₁ with
-- 2|tᵢ − qᵢ n| ≤ |n| (`Integer.BalancedDivision`). With q = q₀ + q₁φ and
-- r = a − b q one has  n·r = b·ρ,  ρ = t − n q  (`scal₀`, `scal₁`), hence
-- n·N r = N ρ.  The box inequality |x² + xy − y²| < m² for 2|x|, 2|y| ≤ m
-- (`box`) gives |N ρ| < n², so |N r| < |N b| (`divide`).
-- `golden-euclidean` packages this as an `Algebra.EuclideanDomain.Euclidean`
-- structure with measure ν z = |N z|; `Algebra.EuclideanDomain.gcd-cert`
-- then gives gcd certificates in G.
-- Reference: G. H. Hardy and E. M. Wright, An Introduction to the Theory of
--   Numbers, 6th ed., Chapter XIV (ℚ(√5) is norm-Euclidean, Theorem 247).
module Algebra.GoldenEuclid where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver as NS using ()
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _+_; _-_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)
open import Algebra.GoldenInteger
open import Integer.SqrtFive using (norm-zero)
open import Integer.BalancedDivision using (balanced-signed)
open import Algebra.EuclideanDomain ring using (Euclidean)

N : G → ℤ
N (u , v) = u * u + u * v - v * v

conj : G → G
conj (u , v) = u + v , - v

scalar : ℤ → G → G
scalar n (u , v) = n * u , n * v

private
  N-mul′ : ∀ u v x y → (u * x + v * y) * (u * x + v * y) + (u * x + v * y) * (u * y + v * x + v * y) - (u * y + v * x + v * y) * (u * y + v * x + v * y)
             ≡ (u * u + u * v - v * v) * (x * x + x * y - y * y)
  N-mul′ = solve-∀
  N-scalar′ : ∀ n u v → (n * u) * (n * u) + (n * u) * (n * v) - (n * v) * (n * v) ≡ (n * n) * (u * u + u * v - v * v)
  N-scalar′ = solve-∀

N-mul : ∀ z w → N (z ⊗ w) ≡ N z * N w
N-mul (u , v) (x , y) = N-mul′ u v x y

N-scalar : ∀ n z → N (scalar n z) ≡ (n * n) * N z
N-scalar n (u , v) = N-scalar′ n u v

-- b ≠ 0 ⇒ N b ≠ 0.
norm-nonzero : ∀ b → b P.≢ 𝟘 → N b P.≢ + 0
norm-nonzero (u , v) b≢0 n0 = b≢0 (pair (proj₁ zeros) (proj₂ zeros))
  where
  zeros : u ≡ + 0 × v ≡ + 0
  zeros = norm-zero u v n0

------------------------------------------------------------------------
-- The box inequality

private
  four-ring : ∀ X Y → 4 ℕ.* (X ℕ.* X ℕ.+ X ℕ.* Y ℕ.+ Y ℕ.* Y) ≡ (2 ℕ.* X) ℕ.* (2 ℕ.* X) ℕ.+ (2 ℕ.* X) ℕ.* (2 ℕ.* Y) ℕ.+ (2 ℕ.* Y) ℕ.* (2 ℕ.* Y)
  four-ring = NS.solve-∀
  three-ring : ∀ k → k ℕ.+ k ℕ.+ k ≡ 3 ℕ.* k
  three-ring = NS.solve-∀

box : ∀ x y m → 2 ℕ.* ∣ x ∣ ℕ.≤ m → 2 ℕ.* ∣ y ∣ ℕ.≤ m → 0 ℕ.< m → ∣ x * x + x * y - y * y ∣ ℕ.< m ℕ.* m
box x y m hx hy 0<m = NP.<-≤-trans lt′ (NP.≤-refl)
  where
  X = ∣ x ∣
  Y = ∣ y ∣
  S = X ℕ.* X ℕ.+ X ℕ.* Y ℕ.+ Y ℕ.* Y
  tri : ∣ x * x + x * y - y * y ∣ ℕ.≤ S
  tri = NP.≤-trans (ZP.∣i-j∣≤∣i∣+∣j∣ (x * x + x * y) (y * y))
          (NP.+-mono-≤ (NP.≤-trans (ZP.∣i+j∣≤∣i∣+∣j∣ (x * x) (x * y))
                  (NP.≤-reflexive (cong₂ ℕ._+_ (ZP.abs-* x x) (ZP.abs-* x y))))
                (NP.≤-reflexive (ZP.abs-* y y)))
  three : 4 ℕ.* S ℕ.≤ 3 ℕ.* (m ℕ.* m)
  three = NP.≤-trans (NP.≤-reflexive (four-ring X Y))
    (NP.≤-trans (NP.+-mono-≤ (NP.+-mono-≤ (NP.*-mono-≤ hx hx) (NP.*-mono-≤ hx hy)) (NP.*-mono-≤ hy hy))
                (NP.≤-reflexive (three-ring (m ℕ.* m))))
  mm : 0 ℕ.< m ℕ.* m
  mm = NP.*-mono-< 0<m 0<m
  lt : 4 ℕ.* S ℕ.< 4 ℕ.* (m ℕ.* m)
  lt = NP.≤-<-trans three (NP.*-monoˡ-< (m ℕ.* m) {{ℕ.>-nonZero mm}} (NP.≤-refl {4}))
  lt′ : ∣ x * x + x * y - y * y ∣ ℕ.< m ℕ.* m
  lt′ = NP.≤-<-trans tri (NP.*-cancelˡ-< 4 S (m ℕ.* m) lt)

private
  scal0 : ∀ a0 a1 b0 b1 q0 q1 → (b0 * b0 + b0 * b1 - b1 * b1) * (a0 + (- (b0 * q0 + b1 * q1))) ≡ (b0 * ((a0 * (b0 + b1) + a1 * (- b1)) - q0 * (b0 * b0 + b0 * b1 - b1 * b1)) + b1 * ((a0 * (- b1) + a1 * (b0 + b1) + a1 * (- b1)) - q1 * (b0 * b0 + b0 * b1 - b1 * b1)))
  scal0 = solve-∀
  split0 : ∀ a0 a1 b0 b1 q0 q1 → a0 ≡ ((b0 * q0 + b1 * q1) + (a0 + (- (b0 * q0 + b1 * q1))))
  split0 = solve-∀
  scal1 : ∀ a0 a1 b0 b1 q0 q1 → (b0 * b0 + b0 * b1 - b1 * b1) * (a1 + (- (b0 * q1 + b1 * q0 + b1 * q1))) ≡ (b0 * ((a0 * (- b1) + a1 * (b0 + b1) + a1 * (- b1)) - q1 * (b0 * b0 + b0 * b1 - b1 * b1)) + b1 * ((a0 * (b0 + b1) + a1 * (- b1)) - q0 * (b0 * b0 + b0 * b1 - b1 * b1)) + b1 * ((a0 * (- b1) + a1 * (b0 + b1) + a1 * (- b1)) - q1 * (b0 * b0 + b0 * b1 - b1 * b1)))
  scal1 = solve-∀
  split1 : ∀ a0 a1 b0 b1 q0 q1 → a1 ≡ ((b0 * q1 + b1 * q0 + b1 * q1) + (a1 + (- (b0 * q1 + b1 * q0 + b1 * q1))))
  split1 = solve-∀

  assoc₃ : ∀ n x → (n * n) * x ≡ n * (n * x)
  assoc₃ = solve-∀

divide : ∀ a b → b P.≢ 𝟘 → Σ G λ q → Σ G λ r → (a ≡ (b ⊗ q) ⊕ r) × (∣ N r ∣ ℕ.< ∣ N b ∣)
divide a@(a0 , a1) b@(b0 , b1) b≢0 = q , r , pair (split0 a0 a1 b0 b1 q0 q1) (split1 a0 a1 b0 b1 q0 q1) , strict
  where
  n : ℤ
  n = N b
  nz : n P.≢ + 0
  nz = norm-nonzero b b≢0
  t : G
  t = a ⊗ conj b
  r0 = balanced-signed (proj₁ t) n nz
  r1 = balanced-signed (proj₂ t) n nz
  q0 q1 : ℤ
  q0 = proj₁ r0
  q1 = proj₁ r1
  q : G
  q = q0 , q1
  ρ : G
  ρ = proj₁ t - q0 * n , proj₂ t - q1 * n
  r : G
  r = a ⊕ ⊖ (b ⊗ q)
  scal : scalar n r ≡ b ⊗ ρ
  scal = pair (scal0 a0 a1 b0 b1 q0 q1) (scal1 a0 a1 b0 b1 q0 q1)
  nonzero-n : ℕ.NonZero ∣ n ∣
  nonzero-n = ℕ.≢-nonZero (λ h → nz (zero-abs h))
    where zero-abs : ∀ {m} → ∣ m ∣ ≡ 0 → m ≡ + 0
          zero-abs {+ .0} refl = refl
  rel : n * N r ≡ N ρ
  rel = ZP.*-cancelˡ-≡ n (n * N r) (N ρ) {{ℤ.≢-nonZero nz}}
    (trans (sym (assoc₃ n (N r))) (trans (sym (N-scalar n r)) (trans (cong N scal) (N-mul b ρ))))
  bnd : ∣ N ρ ∣ ℕ.< ∣ n ∣ ℕ.* ∣ n ∣
  bnd = box (proj₁ ρ) (proj₂ ρ) ∣ n ∣ (proj₂ r0) (proj₂ r1) (NP.n≢0⇒n>0 (λ h → nz (zero-abs′ h)))
    where zero-abs′ : ∀ {m} → ∣ m ∣ ≡ 0 → m ≡ + 0
          zero-abs′ {+ .0} refl = refl
  m k : ℕ
  m = ∣ n ∣
  k = ∣ N r ∣
  strict : k ℕ.< m
  strict = NP.*-cancelˡ-< m k m (P.subst (ℕ._< m ℕ.* m) (trans (cong ∣_∣ (sym rel)) (ZP.abs-* n (N r))) bnd)

open import Data.Product.Properties using (≡-dec)

golden-euclidean : Euclidean
golden-euclidean = record
  { ν = λ z → ∣ N z ∣
  ; zero? = λ z → ≡-dec ZP._≟_ ZP._≟_ z 𝟘
  ; divmod = λ a b b≢0 → let q , r , e , lt = divide a b b≢0 in q , r , e , inj₂ lt }

open import Algebra.EuclideanDomain ring using (gcd-cert)
open import Algebra.CoprimePower ring using (GCD)

-- Extended gcd in ℤ[φ].
golden-gcd : ∀ a b → GCD a b
golden-gcd = gcd-cert golden-euclidean

-- The norm of the regular representation (Algebra.QuadraticAlgebra, A = B = 1)
-- is the norm N used here.
private
  import Algebra.QuadraticAlgebra ZP.+-*-commutativeRing (+ 1) (+ 1) as Q
  import Algebra.FiniteFree ZP.+-*-commutativeRing as FF
  norm-ring : ∀ u v → u * u + + 1 * (u * v) + - (+ 1 * (v * v)) ≡ u * u + u * v - v * v
  norm-ring = solve-∀

norm-agrees : ∀ u v → FF.norm Q.table (Q.quad u v) ≡ N (u , v)
norm-agrees u v = trans (Q.norm-quad u v) (norm-ring u v)
