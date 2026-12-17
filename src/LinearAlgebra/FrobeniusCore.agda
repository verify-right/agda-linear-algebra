{-# OPTIONS --safe --without-K #-}
-- The σ-stable core of a row space, for a ring endomorphism σ of 𝔽_q with σ^(f+1) = id
-- (e.g. a Frobenius x ↦ x^p of 𝔽_{p^(f+1)}).
--
-- Let K_S list generators of ker S. Rows of the σ-closure M of K_Sᵀ are σ^k of kernel vectors of S.
-- Define core S as the kernel generators of M, transposed: its rows c satisfy ⟨σ^k u, c⟩ = 0
-- for every kernel vector u of S and every k.
--   * `core-stable`: σ maps the core into itself. Every row of M is σ of another row of M
--     (`pow-prev`), and σ preserves dot products, so σc is again in ker M.
--   * `core-inside`: every row of core S lies in the row space of S: it annihilates ker S
--     (block k = 0), so `Factorization.row-factor` applies.
--   * `core-maximal`: every σ-stable T with rows in the row space of S lies in the core:
--     σ^m T annihilates ker T for all m, and ⟨σ^k u, t⟩ = σ^k⟨u, σ^(f+1−k) t⟩.
-- Classically, core S = ∩_k σ^k(S), and (core S)^⊥ = ∑_k σ^k(S^⊥).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusCore {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (zero; suc; _*_)
open import Data.Fin.Base as Fin using (toℕ; fromℕ; inject₁; remQuot; combine)
open import Data.Fin.Properties using (_≟_; toℕ-fromℕ; toℕ-inject₁; remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong)
open CommutativeRing Field using (0#; zeroʳ; *-comm) renaming (_+_ to _⊞_; _*_ to _·_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; InRowSpan; comb; row-factor; kernel-mono; factor-kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-assoc)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span)
open import LinearAlgebra.FrobeniusLeg isField inverse nontrivial using (conj; pow; module Closure)

private
  col : ∀ {n} → Row n → Matrix n 1
  col x j _ = x j

  dot-assoc : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) (x : Row p) i →
    dot ((A ∙ B) i) x ≡ dot (A i) (λ j → dot (B j) x)
  dot-assoc A B x i = ∙-assoc A B (col x) i Fin.zero

  dot-zeroˡ : ∀ {n} (r x : Row n) → (∀ i → r i ≡ 0#) → dot r x ≡ 0#
  dot-zeroˡ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (_· x i) (z i)) (zeroˡ′ (x i)))) (zeros′ n)
    where
    open CommutativeRing Field using () renaming (zeroˡ to zeroˡ′)
    open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using () renaming (sum-replicate-zero to zeros″)
    zeros′ : ∀ n → _
    zeros′ n = zeros″ n

module _ (σ : Fin q → Fin q)
  (σ-+ : ∀ a b → σ (a ⊞ b) ≡ σ a ⊞ σ b) (σ-· : ∀ a b → σ (a · b) ≡ σ a · σ b) (σ-0 : σ 0# ≡ 0#)
  {f : ℕ} (period : ∀ x → pow σ (suc f) x ≡ x) where

  open Closure σ {f} period using (closure)

  dot-hom : ∀ {n} (u v : Row n) → σ (dot u v) ≡ dot (λ j → σ (u j)) (λ j → σ (v j))
  dot-hom {zero} u v = σ-0
  dot-hom {suc n} u v = trans (σ-+ _ _) (cong₂ _⊞_ (σ-· (u Fin.zero) (v Fin.zero)) (dot-hom (λ j → u (Fin.suc j)) (λ j → v (Fin.suc j))))

  -- The previous block index, cyclically.
  prev : Fin (suc f) → Fin (suc f)
  prev Fin.zero = fromℕ f
  prev (Fin.suc k) = inject₁ k

  pow-prev : ∀ k x → pow σ (toℕ k) x ≡ σ (pow σ (toℕ (prev k)) x)
  pow-prev Fin.zero x = trans (sym (period x)) (cong (λ m → σ (pow σ m x)) (sym (toℕ-fromℕ f)))
  pow-prev (Fin.suc k) x = cong (λ m → σ (pow σ m x)) (sym (toℕ-inject₁ k))

  module _ {a n} (S : Matrix a n) where
    private
      Ksᵀ : Matrix _ n
      Ksᵀ r j = K S j r
      M = closure Ksᵀ

    core : Matrix _ n
    core s j = K M j s

    private
      core-kernel : ∀ s t → dot (M t) (core s) ≡ 0#
      core-kernel s t = kernel-generators M t s

      -- M t = σ ∘ M t′ for t′ in the previous block.
      row-prev : ∀ t j → M t j ≡ σ (M (combine (prev (proj₁ (remQuot {suc f} _ t))) (proj₂ (remQuot {suc f} _ t))) j)
      row-prev t j = trans (pow-prev k (Ksᵀ i j))
        (cong (λ p → σ (pow σ (toℕ (proj₁ p)) (Ksᵀ (proj₂ p) j))) (sym (remQuot-combine {n = suc f} (prev k) i)))
        where
        k = proj₁ (remQuot {suc f} _ t)
        i = proj₂ (remQuot {suc f} _ t)

      conj-kernel : ∀ s → Kernel M (λ j → σ (core s j))
      conj-kernel s t = trans (dot-cong′ (row-prev t))
        (trans (sym (dot-hom (M _) (core s))) (trans (cong σ (core-kernel s _)) σ-0))
        where
        dot-cong′ : ∀ {u u′ : Row n} {x : Row n} → (∀ j → u j ≡ u′ j) → dot u x ≡ dot u′ x
        dot-cong′ {x = x} e = sum-cong-≋ (λ j → cong (_· x j) (e j))

    core-stable : Factors (conj σ core) core
    core-stable = (λ s i → dot (Coord M i) (λ j → σ (core s j))) , λ s j →
      sym (trans (dot-sym _ (λ i → core i j)) (generators-span M (λ j′ → σ (core s j′)) (conj-kernel s) j))

    core-inside : ∀ s → InRowSpan S (core s)
    core-inside s = row-factor S (core s) λ v kv →
      trans (dot-cong (core s) (λ j → sym (generators-span S v kv j)))
        (trans (sym (dot-assoc core (K S) (λ i → dot (Coord S i) v) s))
          (dot-zeroˡ _ _ (λ i → trans (dot-sym (core s) (λ j → K S j i)) (block-zero i))))
      where
      -- Row (0, i) of M is column i of K_S.
      block-zero : ∀ i → dot (λ j → K S j i) (core s) ≡ 0#
      block-zero i = trans (dot-cong′′ (λ j → cong (λ p → pow σ (toℕ (proj₁ p)) (Ksᵀ (proj₂ p) j)) (remQuot-combine {n = suc f} Fin.zero i)))
        (core-kernel s (combine {suc f} Fin.zero i))
        where
        dot-cong′′ : ∀ {u u′ : Row n} {x : Row n} → (∀ j → u′ j ≡ u j) → dot u x ≡ dot u′ x
        dot-cong′′ {x = x} e = sum-cong-≋ (λ j → cong (_· x j) (sym (e j)))

    -- Maximality: every σ-stable T whose rows lie in the row space of S lies in the core.
    pow-0 : ∀ k → pow σ k 0# ≡ 0#
    pow-0 zero = refl
    pow-0 (suc k) = trans (cong σ (pow-0 k)) σ-0

    pow-hom : ∀ k {m} (u w : Row m) → pow σ k (dot u w) ≡ dot (λ j → pow σ k (u j)) (λ j → pow σ k (w j))
    pow-hom zero u w = refl
    pow-hom (suc k) u w = trans (cong σ (pow-hom k u w)) (dot-hom (λ j → pow σ k (u j)) (λ j → pow σ k (w j)))

    pow-add : ∀ a b x → pow σ (a N.+ b) x ≡ pow σ a (pow σ b x)
    pow-add zero b x = refl
    pow-add (suc a) b x = cong σ (pow-add a b x)

    core-maximal : ∀ {p} (T : Matrix p n) → Factors (conj σ T) T → Factors T S → Factors T core
    core-maximal T stable TS = (λ r i → dot (Coord M i) (T r)) , λ r j →
      sym (trans (dot-sym _ (λ i → core i j)) (generators-span M (T r) (in-kernel r) j))
      where
      -- σ^m applied to a row of T annihilates ker T.
      L : ∀ m r v → Kernel T v → dot (λ j → pow σ m (T r j)) v ≡ 0#
      L zero r v kv = kv r
      L (suc m) r v kv with row-factor T (λ j → pow σ m (T r j)) (λ v′ kv′ → L m r v′ kv′)
      ... | G , eq = kernel-mono (conj σ T) (λ i → σ (G i)) (λ j → σ (pow σ m (T r j)))
            (λ j → trans (cong σ (eq j)) (dot-hom G (λ i → T i j))) v (factor-kernel T (conj σ T) stable v kv)

      in-kernel : ∀ r → Kernel M (T r)
      in-kernel r t = trans (dot-cong (λ j → pow σ k (K S j i)) unfold)
        (trans (sym (pow-hom k (λ j → K S j i) w)) (trans (cong (pow σ k) vanish) (pow-0 k)))
        where
        k = toℕ (proj₁ (remQuot {suc f} _ t))
        i = proj₂ (remQuot {suc f} _ t)
        m = suc f N.∸ k
        w = λ j → pow σ m (T r j)
        k≤ : k N.≤ suc f
        k≤ = Data.Nat.Properties.<⇒≤ (Data.Fin.Properties.toℕ<n (proj₁ (remQuot {suc f} _ t)))
          where import Data.Nat.Properties; import Data.Fin.Properties
        unfold : ∀ j → T r j ≡ pow σ k (w j)
        unfold j = trans (sym (period (T r j)))
          (trans (cong (λ e → pow σ e (T r j)) (sym (Data.Nat.Properties.m+[n∸m]≡n k≤))) (pow-add k m (T r j)))
          where import Data.Nat.Properties
        u-kernel : Kernel S (λ j → K S j i)
        u-kernel i′ = kernel-generators S i′ i
        vanish : dot (λ j → K S j i) w ≡ 0#
        vanish = trans (dot-sym _ w) (L m r (λ j → K S j i) (factor-kernel S T TS _ u-kernel))
