{-# OPTIONS --safe --without-K #-}
-- Local rank preservation for the kernel of an explicit matrix over a discrete field.
--
-- For H (m × n) over a discrete field F (decidable equality, inverses of nonzero elements,
-- 1 ≠ 0) the relation space Kernel H ⊆ F^n has a decidable "smaller support" test, so
-- `CircuitDecomposition` applies unconditionally (`kernel-local`): on c with at most k+1
-- nonzero entries,  H c = 0  ⇔  c ∈ W_{≤k}, the span of the circuits of ker H of support ≤ k+1.
--
-- Decision procedure (`smaller?` and `kernel-local` are in `KernelCircuitsLocal`).  `nonzero-kernel?` decides whether ker H has a nonzero vector, by
-- recursion on the echelon shape of `Elimination.eliminate H` (a free column gives the
-- vector (1, …); a pivot column is determined by the later ones).  Whether c has a nonzero
-- relation d with supp d ⊆ supp c and dᵢ = 0 for a given i ∈ supp c is the same question for
-- H stacked with the unit rows e_k, k ∉ supp c or k = i (`stack`, `kernel-stack`);
-- finitely many i are tried (`smaller?`).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer UTM, 1987, Chapter II, §5.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
open import Data.Fin.Base as Fin using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)
open import Relation.Nullary.Decidable using (map′; dec-true; _×-dec_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
module LinearAlgebra.KernelCircuits {F : Set}
  {_⊕_ _⊗_ : F → F → F} {⊖_ : F → F} {𝟘 𝟙 : F}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : Decidable {A = F} _≡_)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (all?; any?; splitAt-↑ˡ; splitAt-↑ʳ) renaming (_≟_ to _≟ᶠ_)
open import Data.Vec.Functional using (tail) renaming (_∷_ to cons)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; *-comm; *-identityˡ; zeroˡ; zeroʳ; +-identityˡ; +-identityʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)

Zero : ∀ {n} → Row n → Set
Zero x = ∀ i → x i ≡ 0#

------------------------------------------------------------------------
-- Dot product laws over an abstract discrete field

dot-sym : ∀ {n} (r x : Row n) → dot r x ≡ dot x r
dot-sym {n} r x = sum-cong-≋ {n} (λ j → *-comm (r j) (x j))

dot-zeroʳ : ∀ {n} (r x : Row n) → Zero x → dot r x ≡ 0#
dot-zeroʳ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (r i *_) (z i)) (zeroʳ (r i)))) (sum-zero n)

dot-zeroˡ : ∀ {n} (r x : Row n) → Zero r → dot r x ≡ 0#
dot-zeroˡ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (_* x i) (z i)) (zeroˡ (x i)))) (sum-zero n)

dot-+ʳ : ∀ {n} (r x y : Row n) → dot r (λ a → x a + y a) ≡ dot r x + dot r y
dot-+ʳ r x y = trans (dot-sym r _) (trans (dot-add x y r) (cong₂ _+_ (dot-sym x r) (dot-sym y r)))

dot-scaleʳ : ∀ {n} a (r x : Row n) → dot r (λ i → a * x i) ≡ a * dot r x
dot-scaleʳ a r x = trans (dot-sym r _) (trans (dot-scale a x r) (cong (a *_) (dot-sym x r)))

-- Σ_j δ_{kj} x_j = x_k
delta : ∀ {n} → Fin n → Row n
delta k j = if does (k ≟ᶠ j) then 1# else 0#

dot-delta : ∀ {n} (k : Fin n) (x : Row n) → dot (delta k) x ≡ x k
dot-delta {suc n} zero x = trans (cong₂ _+_ (*-identityˡ _) (trans (sum-cong-≋ {n} (λ j → zeroˡ _)) (sum-zero n))) (+-identityʳ _)
dot-delta {suc n} (suc k) x = trans (cong₂ _+_ (zeroˡ _) (dot-delta k (tail x))) (+-identityˡ _)

------------------------------------------------------------------------
-- Is there a nonzero kernel vector?

zero? : ∀ {n} (x : Row n) → Dec (Zero x)
zero? x = all? (λ i → x i ≟ 0#)

nonzero-fit? : ∀ {n} (e : Echelon n) → Dec (∃ λ x → Fits e x × ¬ Zero x)
nonzero-fit? end = no (λ { (x , _ , nz) → nz (λ ()) })
nonzero-fit? (free e) = yes (cons 1# (encode e (λ _ → 0#)) , valid e _ , λ z → nontrivial (z zero))
nonzero-fit? (pivot r e) = pivot-case r e (nonzero-fit? e)
  where
  pivot-case : ∀ {n} (r : Row n) (e : Echelon n) → Dec (∃ λ x → Fits e x × ¬ Zero x) →
    Dec (∃ λ x → Fits (pivot r e) x × ¬ Zero x)
  pivot-case r e (yes (y , fy , nz)) = yes (cons (dot r y) y , (refl , fy) , λ z → nz (λ i → z (suc i)))
  pivot-case r e (no ¬w) = no (λ { (x , (eq , fx) , nz) → nz (zeroed x eq fx) })
    where
    zeroed : ∀ x → x zero ≡ dot r (tail x) → Fits e (tail x) → Zero x
    zeroed x eq fx = tailcase x eq fx (zero? (tail x)) where
      tailcase : ∀ x → x zero ≡ dot r (tail x) → Fits e (tail x) → Dec (Zero (tail x)) → Zero x
      tailcase x eq fx (yes z) zero = trans eq (dot-zeroʳ r (tail x) z)
      tailcase x eq fx (yes z) (suc i) = z i
      tailcase x eq fx (no nz) = ⊥-elim (¬w (tail x , fx , nz))

nonzero-kernel? : ∀ {m n} (H : Matrix m n) → Dec (∃ λ x → Kernel H x × ¬ Zero x)
nonzero-kernel? H = go (eliminate H)
  where
  go : Reduction H → Dec (∃ λ x → Kernel H x × ¬ Zero x)
  go R = map′ (λ { (x , f , nz) → x , backward R x f , nz })
              (λ { (x , k , nz) → x , forward R x k , nz })
              (nonzero-fit? (shape R))

------------------------------------------------------------------------
-- Forcing coordinates to vanish: stack unit rows under H

mask-row : ∀ {n} → (Fin n → Bool) → Fin n → Row n
mask-row b k j = if b k then delta k j else 0#

dot-mask : ∀ {n} (b : Fin n → Bool) k (x : Row n) → dot (mask-row b k) x ≡ (if b k then x k else 0#)
dot-mask b k x = aux (b k)
  where
  aux : ∀ t → dot (λ j → if t then delta k j else 0#) x ≡ (if t then x k else 0#)
  aux true = dot-delta k x
  aux false = dot-zeroˡ _ x (λ _ → refl)

stack : ∀ {m n} → Matrix m n → (Fin n → Bool) → Matrix (m ℕ.+ n) n
stack {m} H b p = [ H , mask-row b ] (splitAt m p)

kernel-stack : ∀ {m n} (H : Matrix m n) b (x : Row n) →
  (Kernel (stack H b) x → Kernel H x × (∀ k → b k ≡ true → x k ≡ 0#)) ×
  (Kernel H x × (∀ k → b k ≡ true → x k ≡ 0#) → Kernel (stack H b) x)
kernel-stack {m} {n} H b x = fwd , bwd
  where
  fwd : Kernel (stack H b) x → Kernel H x × (∀ k → b k ≡ true → x k ≡ 0#)
  fwd K = (λ i → trans (sym (cong (λ s → dot ([ H , mask-row b ] s) x) (splitAt-↑ˡ m i n))) (K (i ↑ˡ n))) ,
          (λ k bk → aux k (b k) bk (trans (sym (dot-mask b k x))
            (trans (sym (cong (λ s → dot ([ H , mask-row b ] s) x) (splitAt-↑ʳ m n k))) (K (m ↑ʳ k)))))
    where aux : ∀ k t → t ≡ true → (if t then x k else 0#) ≡ 0# → x k ≡ 0#
          aux k true _ h = h
          aux k false ()
  bwd : Kernel H x × (∀ k → b k ≡ true → x k ≡ 0#) → Kernel (stack H b) x
  bwd (KH , KB) p = pt (splitAt m p)
    where
    pt : ∀ s → dot ([ H , mask-row b ] s) x ≡ 0#
    pt (inj₁ i) = KH i
    pt (inj₂ k) = trans (dot-mask b k x) (sel (b k) (KB k))
      where sel : ∀ t → (t ≡ true → x k ≡ 0#) → (if t then x k else 0#) ≡ 0#
            sel true h = h refl
            sel false h = refl
