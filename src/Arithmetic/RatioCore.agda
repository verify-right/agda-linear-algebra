{-# OPTIONS --safe --without-K #-}
module Arithmetic.RatioCore where

-- The exponent arithmetic behind the cleared ratio theorem
-- (fermionic-state-count-C2-reviewed.md §6), over ℕ and independent of the
-- state count.
--
--   `ratio-core`  upper bound DX ≤ (Y·u)^X1, lower bound u^A1 ≤ c^A1·DH and the
--                 absorption  Y^(X1·B)·c^(A1·A) ≤ u^Δ  with  A1·A = X1·B + Δ
--                 give  DX^B ≤ DH^A.
--   `choose-j`    an explicit j with (60000 j + 2)·bB + (8 j + 1)·aA ≤ 16 j²·Δ.
--   `natsqrt`     y² ≤ n < (y+1)², by induction on n.

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _+_; _*_; _^_; _≤_; _<_; NonZero)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (yes; no)
open import Data.Product.Base using (_×_; _,_; ∃-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  nz : ∀ {n} → 0 < n → NonZero n
  nz (s≤s _) = _

ratio-core : ∀ u Y c DX DH A1 X1 A B Δ → 0 < c →
  A1 * A ≡ X1 * B + Δ →
  DX ≤ (Y * u) ^ X1 →
  u ^ A1 ≤ c ^ A1 * DH →
  Y ^ (X1 * B) * c ^ (A1 * A) ≤ u ^ Δ →
  DX ^ B ≤ DH ^ A
ratio-core u Y c DX DH A1 X1 A B Δ 0<c eq hU hL hK = *-cancelˡ-≤ (c ^ (A1 * A)) final
  where
  instance _ = nz 0<c
  instance _ = nz (m^n>0 c (A1 * A))
  t1 : DX ^ B ≤ Y ^ (X1 * B) * u ^ (X1 * B)
  t1 = ≤-trans (^-monoˡ-≤ B hU)
         (≤-trans (≤-reflexive (^-*-assoc (Y * u) X1 B))
                  (≤-reflexive (^-distribʳ-* (X1 * B) Y u)))
  t2 : c ^ (A1 * A) * DX ^ B ≤ u ^ (A1 * A)
  t2 = begin
    c ^ (A1 * A) * DX ^ B                     ≤⟨ *-monoʳ-≤ (c ^ (A1 * A)) t1 ⟩
    c ^ (A1 * A) * (Y ^ (X1 * B) * u ^ (X1 * B)) ≡⟨ sw ⟩
    (Y ^ (X1 * B) * c ^ (A1 * A)) * u ^ (X1 * B) ≤⟨ *-monoˡ-≤ (u ^ (X1 * B)) hK ⟩
    u ^ Δ * u ^ (X1 * B)                      ≡⟨ sym (^-distribˡ-+-* u Δ (X1 * B)) ⟩
    u ^ (Δ + X1 * B)                          ≡⟨ cong (u ^_) (trans (+-comm Δ (X1 * B)) (sym eq)) ⟩
    u ^ (A1 * A) ∎
    where
    open ≤-Reasoning
    sw : c ^ (A1 * A) * (Y ^ (X1 * B) * u ^ (X1 * B)) ≡ (Y ^ (X1 * B) * c ^ (A1 * A)) * u ^ (X1 * B)
    sw = sw′ (c ^ (A1 * A)) (Y ^ (X1 * B)) (u ^ (X1 * B))
      where sw′ : ∀ a b d → a * (b * d) ≡ (b * a) * d
            sw′ = solve-∀
  t3 : u ^ (A1 * A) ≤ c ^ (A1 * A) * DH ^ A
  t3 = ≤-trans (≤-reflexive (sym (^-*-assoc u A1 A)))
         (≤-trans (^-monoˡ-≤ A hL)
           (≤-trans (≤-reflexive (^-distribʳ-* A (c ^ A1) DH))
                    (≤-reflexive (cong (_* DH ^ A) (^-*-assoc c A1 A)))))
  final : c ^ (A1 * A) * DX ^ B ≤ c ^ (A1 * A) * DH ^ A
  final = ≤-trans t2 t3

-- Absorption inequality for any j ≥ max(1, 60002 bB + 9 aA); Δ ≥ 1.
choose-j-gen : ∀ j bB aA Δ → 0 < Δ → 60002 * bB + 9 * aA ≤ j → 1 ≤ j →
  (60000 * j + 2) * bB + (8 * j + 1) * aA ≤ 16 * (j * j) * Δ
choose-j-gen (suc j') bB aA Δ 0<Δ Sj _ = ≤-trans lhs (≤-trans (*-monoʳ-≤ (suc j') Sj) (≤-trans jj (m≤m*n (16 * (suc j' * suc j')) Δ {{nz 0<Δ}})))
  where
  lhs : (60000 * suc j' + 2) * bB + (8 * suc j' + 1) * aA ≤ suc j' * (60002 * bB + 9 * aA)
  lhs = ≤-trans (m≤m+n _ (2 * j' * bB + j' * aA)) (≤-reflexive (sym (e j' bB aA)))
    where e : ∀ j' bB aA → suc j' * (60002 * bB + 9 * aA) ≡
                (60000 * suc j' + 2) * bB + (8 * suc j' + 1) * aA + (2 * j' * bB + j' * aA)
          e = solve-∀
  jj : suc j' * suc j' ≤ 16 * (suc j' * suc j')
  jj = m≤n*m _ 16

-- A computable choice of j.
j₀ : ℕ → ℕ → ℕ
j₀ bB aA = 256 + (60002 * bB + 9 * aA)

j₀≥256 : ∀ bB aA → 256 ≤ j₀ bB aA
j₀≥256 bB aA = m≤m+n 256 _

choose-j : ∀ bB aA Δ → 0 < Δ →
  (60000 * j₀ bB aA + 2) * bB + (8 * j₀ bB aA + 1) * aA ≤ 16 * (j₀ bB aA * j₀ bB aA) * Δ
choose-j bB aA Δ 0<Δ = choose-j-gen (j₀ bB aA) bB aA Δ 0<Δ (m≤n+m _ 256)
  (≤-trans (s≤s z≤n) (j₀≥256 bB aA))

s-le : ∀ x T → 0 < T → suc x ≤ x + T
s-le x T 0<T = ≤-trans (≤-reflexive (+-comm 1 x)) (+-monoʳ-≤ x 0<T)

-- Scaled integer square root: y²·T ≤ n < (y+1)²·T for T ≥ 1, by induction on n.
natsqrt : ∀ T n → 0 < T → ∃[ y ] (y * y * T ≤ n × n < suc y * suc y * T)
natsqrt T zero 0<T = zero , z≤n , ≤-trans 0<T (≤-reflexive (sym (one T)))
  where one : ∀ T → 1 * 1 * T ≡ T
        one = solve-∀
natsqrt T (suc n) 0<T with natsqrt T n 0<T
... | y , lo , hi with suc n <? suc y * suc y * T
...   | yes p = y , ≤-trans lo (n≤1+n n) , p
...   | no ¬p = suc y , ≮⇒≥ ¬p ,
  ≤-trans (s≤s hi) (≤-trans (s-le (suc y * suc y * T) T 0<T) (≤-trans (+-monoʳ-≤ _ (m≤m+n T ((2 * y + 2) * T))) (≤-reflexive (sym (e y T)))))
  where e : ∀ y T → suc (suc y) * suc (suc y) * T ≡ suc y * suc y * T + (T + (2 * y + 2) * T)
        e = solve-∀

-- 2ⁿ > n.
n<2^n : ∀ n → n < 2 ^ n
n<2^n zero = s≤s z≤n
n<2^n (suc n) = ≤-trans (s≤s (n<2^n n)) (≤-trans (+-monoˡ-≤ (2 ^ n) (m^n>0 2 n)) (≤-reflexive (cong (2 ^ n +_) (sym (+-identityʳ (2 ^ n))))))
