{-# OPTIONS --safe --without-K #-}
-- The direct sum of partial permutation matrices is a partial permutation matrix.
--
-- If M : m × n has r ones and N : p × q has s ones (`Matrix.PartialPermutation.PP`), then dsum M N
-- (`Matrix.DirectSum`) has r + s ones: those of M, then those of N shifted by (m, n).
--   * `pp-dsum`: PP M r → PP N s → PP (dsum M N) (r + s).
-- Together with `Matrix.PartialPermutation.pp-vanishing` this gives the rank of a direct sum of such matrices
-- without a Laplace expansion along blocks.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.PartialPermutationSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Empty using (⊥; ⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.BlockCat semiring using (vcat; hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; fin-cases)
open import Matrix.DirectSum R using (dsum; Zm)
open import Matrix.PartialPermutation R

private
  variable m n p q r s : ℕ

dsum-ll : ∀ (A : Matrix m n) (B : Matrix p q) a b → dsum A B (a ↑ˡ p) (b ↑ˡ q) P.≡ A a b
dsum-ll {m = m} {n = n} {p = p} {q = q} A B a b = P.trans (vcat-↑ˡ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) a (b ↑ˡ q)) (hcat-↑ˡ A (Zm {m} {q}) a b)

dsum-lr : ∀ (A : Matrix m n) (B : Matrix p q) a y → dsum A B (a ↑ˡ p) (n ↑ʳ y) P.≡ 0#
dsum-lr {m = m} {n = n} {p = p} {q = q} A B a y = P.trans (vcat-↑ˡ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) a (n ↑ʳ y)) (hcat-↑ʳ A (Zm {m} {q}) a y)

dsum-rl : ∀ (A : Matrix m n) (B : Matrix p q) x b → dsum A B (m ↑ʳ x) (b ↑ˡ q) P.≡ 0#
dsum-rl {m = m} {n = n} {p = p} {q = q} A B x b = P.trans (vcat-↑ʳ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) x (b ↑ˡ q)) (hcat-↑ˡ (Zm {p} {n}) B x b)

dsum-rr : ∀ (A : Matrix m n) (B : Matrix p q) x y → dsum A B (m ↑ʳ x) (n ↑ʳ y) P.≡ B x y
dsum-rr {m = m} {n = n} {p = p} {q = q} A B x y = P.trans (vcat-↑ʳ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) x (n ↑ʳ y)) (hcat-↑ʳ (Zm {p} {n}) B x y)

-- Concatenation of index maps: f on the first r positions, g on the next s.
pair : ∀ {X : Set} (f : Fin r → X) (g : Fin s → X) → Fin (r ℕ.+ s) → X
pair {r = r} f g x = [ f , g ] (splitAt r x)

pair-↑ˡ : ∀ {X : Set} (f : Fin r → X) (g : Fin s → X) a → pair f g (a ↑ˡ s) P.≡ f a
pair-↑ˡ {r = r} {s = s} f g a rewrite FP.splitAt-↑ˡ r a s = P.refl

pair-↑ʳ : ∀ {X : Set} (f : Fin r → X) (g : Fin s → X) b → pair f g (r ↑ʳ b) P.≡ g b
pair-↑ʳ {r = r} {s = s} f g b rewrite FP.splitAt-↑ʳ r s b = P.refl

private
  ↑ˡ≢↑ʳ : ∀ {k} (a : Fin m) (b : Fin k) → a ↑ˡ k P.≡ m ↑ʳ b → ⊥
  ↑ˡ≢↑ʳ {m = m} {k} a b e with P.trans (P.sym (FP.splitAt-↑ˡ m a k)) (P.trans (P.cong (splitAt m) e) (FP.splitAt-↑ʳ m k b))
  ... | ()

  ↑ʳ-inj : ∀ {k} (b b′ : Fin k) → m ↑ʳ b P.≡ m ↑ʳ b′ → b P.≡ b′
  ↑ʳ-inj {m = m} {k} b b′ e with P.trans (P.sym (FP.splitAt-↑ʳ m k b)) (P.trans (P.cong (splitAt m) e) (FP.splitAt-↑ʳ m k b′))
  ... | P.refl = P.refl

  -- An index map that sends the left block through f and the right block through g is injective.
  inj : ∀ {m n} (u : Fin (r ℕ.+ s) → Fin (m ℕ.+ n)) (f : Fin r → Fin m) (g : Fin s → Fin n) →
    (∀ a → u (a ↑ˡ s) P.≡ f a ↑ˡ n) → (∀ b → u (r ↑ʳ b) P.≡ m ↑ʳ g b) →
    (∀ {a b} → f a P.≡ f b → a P.≡ b) → (∀ {a b} → g a P.≡ g b → a P.≡ b) → ∀ {x y} → u x P.≡ u y → x P.≡ y
  inj {r = r} {s = s} {m} {n} u f g ul ur fi gi {x} {y} =
    fin-cases r s (λ x → u x P.≡ u y → x P.≡ y)
      (λ a → fin-cases r s (λ y → u (a ↑ˡ s) P.≡ u y → a ↑ˡ s P.≡ y)
        (λ a′ e → P.cong (_↑ˡ s) (fi (FP.↑ˡ-injective n _ _ (P.trans (P.sym (ul a)) (P.trans e (ul a′))))))
        (λ b e → ⊥-elim (↑ˡ≢↑ʳ _ _ (P.trans (P.sym (ul a)) (P.trans e (ur b))))) y)
      (λ b → fin-cases r s (λ y → u (r ↑ʳ b) P.≡ u y → r ↑ʳ b P.≡ y)
        (λ a e → ⊥-elim (↑ˡ≢↑ʳ _ _ (P.sym (P.trans (P.sym (ur b)) (P.trans e (ul a))))))
        (λ b′ e → P.cong (r ↑ʳ_) (gi (↑ʳ-inj _ _ (P.trans (P.sym (ur b)) (P.trans e (ur b′)))))) y) x

module _ {A : Matrix m n} {B : Matrix p q} (PA : PP A r) (PB : PP B s) where
  private
    module PA = PP PA
    module PB = PP PB

  ι′ : Fin (r ℕ.+ s) → Fin (m ℕ.+ p)
  ι′ = pair (λ a → PA.ι a ↑ˡ p) (λ b → m ↑ʳ PB.ι b)

  κ′ : Fin (r ℕ.+ s) → Fin (n ℕ.+ q)
  κ′ = pair (λ a → PA.κ a ↑ˡ q) (λ b → n ↑ʳ PB.κ b)

  private
    ιl : ∀ a → ι′ (a ↑ˡ s) P.≡ PA.ι a ↑ˡ p
    ιl = pair-↑ˡ (λ a → PA.ι a ↑ˡ p) (λ b → m ↑ʳ PB.ι b)
    ιr : ∀ b → ι′ (r ↑ʳ b) P.≡ m ↑ʳ PB.ι b
    ιr = pair-↑ʳ (λ a → PA.ι a ↑ˡ p) (λ b → m ↑ʳ PB.ι b)
    κl : ∀ a → κ′ (a ↑ˡ s) P.≡ PA.κ a ↑ˡ q
    κl = pair-↑ˡ (λ a → PA.κ a ↑ˡ q) (λ b → n ↑ʳ PB.κ b)
    κr : ∀ b → κ′ (r ↑ʳ b) P.≡ n ↑ʳ PB.κ b
    κr = pair-↑ʳ (λ a → PA.κ a ↑ˡ q) (λ b → n ↑ʳ PB.κ b)

    hit : ∀ x → dsum A B (ι′ x) (κ′ x) ≈ 1#
    hit = fin-cases r s (λ x → dsum A B (ι′ x) (κ′ x) ≈ 1#)
      (λ a → trans (reflexive (P.trans (P.cong₂ (dsum A B) (ιl a) (κl a)) (dsum-ll A B (PA.ι a) (PA.κ a)))) (PA.hit a))
      (λ b → trans (reflexive (P.trans (P.cong₂ (dsum A B) (ιr b) (κr b)) (dsum-rr A B (PB.ι b) (PB.κ b)))) (PB.hit b))

    miss : ∀ x y → (∀ c → ι′ c P.≡ x → κ′ c P.≡ y → ⊥) → dsum A B x y ≈ 0#
    miss = fin-cases m p (λ x → ∀ y → (∀ c → ι′ c P.≡ x → κ′ c P.≡ y → ⊥) → dsum A B x y ≈ 0#)
      (λ a → fin-cases n q (λ y → (∀ c → ι′ c P.≡ a ↑ˡ p → κ′ c P.≡ y → ⊥) → dsum A B (a ↑ˡ p) y ≈ 0#)
        (λ b h → trans (reflexive (dsum-ll A B a b)) (PA.miss a b (λ c ic kc →
          h (c ↑ˡ s) (P.trans (ιl c) (P.cong (_↑ˡ p) ic)) (P.trans (κl c) (P.cong (_↑ˡ q) kc)))))
        (λ y h → reflexive (dsum-lr A B a y)))
      (λ x → fin-cases n q (λ y → (∀ c → ι′ c P.≡ m ↑ʳ x → κ′ c P.≡ y → ⊥) → dsum A B (m ↑ʳ x) y ≈ 0#)
        (λ b h → reflexive (dsum-rl A B x b))
        (λ y h → trans (reflexive (dsum-rr A B x y)) (PB.miss x y (λ c ic kc →
          h (r ↑ʳ c) (P.trans (ιr c) (P.cong (m ↑ʳ_) ic)) (P.trans (κr c) (P.cong (n ↑ʳ_) kc))))))

  pp-dsum : PP (dsum A B) (r ℕ.+ s)
  pp-dsum = record
    { ι = ι′ ; κ = κ′
    ; ι-inj = inj ι′ PA.ι PB.ι ιl ιr PA.ι-inj PB.ι-inj
    ; κ-inj = inj κ′ PA.κ PB.κ κl κr PA.κ-inj PB.κ-inj
    ; hit = hit ; miss = miss }
