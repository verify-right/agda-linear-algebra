{-# OPTIONS --safe --without-K #-}
-- The signed dual of a composite: D(S ∘ R) = D(S) ∘ D(R).
--
-- R(x,y) : A x + B y = 0,  S(y,z) : C y + D z = 0,  (S∘R)(x,z) ⇔ ∃y. R(x,y) ∧ S(y,z).
-- (u,w) ∈ D(S∘R) ⇔ ∃v. (u,v) ∈ D(R) ∧ (v,w) ∈ D(S).
-- The witness v is found by one application of the Fredholm alternative to the matrix
--     T = [A B 0; 0 C D]   and the vector (u, 0, −w):
-- every (x,y,z) ∈ ker T has (x,z) ∈ S∘R, so (u,0,−w)·(x,y,z) = x·u − z·w = 0. Hence
-- (u,0,−w) = λ₁·[A B 0] + λ₂·[0 C D], and v = Cᵀλ₂ = −Bᵀλ₁.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.SignedComposition {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Fin.Base as Fin using (splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; Kernel; _≐_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack-top; stack-bottom)
open import Matrix.Concat using (vcat; hcat; vcat-top; vcat-bottom; hcat-left; hcat-right)
open import LinearAlgebra.Factorization isField _≟_ inverse using (alternative; comb)
open import Presentation.Join isField inverse nontrivial using (dot-cat; dot-++; sum-split)
open import Data.Vec.Functional using (_++_)
open import Data.Vec.Functional.Properties using (lookup-++ˡ; lookup-++ʳ)
open import Presentation.SignedDuality isField inverse nontrivial using (Rel; Dual; DualWitness; dual-sound; dual-complete; eq-neg; dot-neg)
import Presentation.Image isField inverse nontrivial as Image
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
open CommutativeRing Field using (_*_; 0#; -_; -‿inverseʳ; +-assoc; +-identityˡ; +-identityʳ; +-comm; zeroˡ)
  renaming (_+_ to _⊞_)

private
  zero-comb : ∀ {r d} (l : Row r) (j : Fin d) → comb l (λ _ _ → 0#) j ≡ 0#
  zero-comb l j = Image.dot-zeroVec l

  -- comb over a stacked matrix splits.
  comb-stack : ∀ {r s d} (U : Matrix r d) (V : Matrix s d) (l : Row (r ℕ.+ s)) j →
    comb l (vcat U V) j ≡ comb (λ i → l (i ↑ˡ s)) U j ⊞ comb (λ i → l (r ↑ʳ i)) V j
  comb-stack {r} {s} U V l j = trans (sum-split r (λ i → l i * vcat U V i j))
    (cong₂ _⊞_ (sum-cong-≋ (λ i → cong (λ f → l (i ↑ˡ s) * f j) (vcat-top U V i)))
               (sum-cong-≋ (λ i → cong (λ f → l (r ↑ʳ i) * f j) (vcat-bottom U V i))))

  comb-cat : ∀ {r a b} (U : Matrix r a) (V : Matrix r b) (l : Row r) →
    (∀ j → comb l (hcat U V) (j ↑ˡ b) ≡ comb l U j) × (∀ j → comb l (hcat U V) (a ↑ʳ j) ≡ comb l V j)
  comb-cat {a = a} {b} U V l = (λ j → dot-cong l {λ i → hcat U V i (j ↑ˡ b)} {λ i → U i j} (λ i → hcat-left U V i j))
                             , (λ j → dot-cong l {λ i → hcat U V i (a ↑ʳ j)} {λ i → V i j} (λ i → hcat-right U V i j))

module _ {m n a b c : ℕ} (A : Matrix m a) (B : Matrix m b) (C : Matrix n b) (D : Matrix n c) where

  -- The composite relation, and its dual.
  Comp : Row a → Row c → Set
  Comp x z = Σ (Row b) λ y → Rel A B x y × Rel C D y z

  -- (u,w) ∈ D(S) ∘ D(R)
  DualComp : Row a → Row c → Set
  DualComp u w = Σ (Row b) λ v → Dual A B u v × Dual C D v w

  -- ⊇: easy direction.
  compose-dual : ∀ u w → DualComp u w → ∀ x z → Comp x z → dot x u ≡ dot z w
  compose-dual u w (v , dR , dS) x z (y , r , s) = trans (dR x y r) (dS y z s)

  private
    Z1 : Matrix m c
    Z1 _ _ = 0#
    Z2 : Matrix n a
    Z2 _ _ = 0#
    T : Matrix (m ℕ.+ n) ((a ℕ.+ b) ℕ.+ c)
    T = vcat (hcat (hcat A B) Z1) (hcat (hcat Z2 C) D)
    g : Row a → Row c → Row ((a ℕ.+ b) ℕ.+ c)
    g u w = (u ++ (λ _ → 0#)) ++ (λ j → - w j)

  -- ⊆: the intermediate dual witness.
  dual-comp : ∀ u w → (∀ x z → Comp x z → dot x u ≡ dot z w) → DualComp u w
  dual-comp u w d with alternative T (g u w)
  ... | inj₁ (l , eq) = v , dual-sound A B u v wR , dual-sound C D v w wS
    where
    l₁ : Row m
    l₁ i = l (i ↑ˡ n)
    l₂ : Row n
    l₂ i = l (m ↑ʳ i)
    T₁ = hcat (hcat A B) Z1
    T₂ = hcat (hcat Z2 C) D
    v : Row b
    v j = comb l₂ C j
    -- the column of T at a left-block index X ↑ˡ c, and at the last block
    left-col : ∀ X → comb l T (X ↑ˡ c) ≡ comb l₁ (hcat A B) X ⊞ comb l₂ (hcat Z2 C) X
    left-col X = trans (comb-stack T₁ T₂ l (X ↑ˡ c))
      (cong₂ _⊞_ (proj₁ (comb-cat (hcat A B) Z1 l₁) X) (proj₁ (comb-cat (hcat Z2 C) D l₂) X))
    right-col : ∀ k → comb l T ((a ℕ.+ b) ↑ʳ k) ≡ comb l₁ Z1 k ⊞ comb l₂ D k
    right-col k = trans (comb-stack T₁ T₂ l _)
      (cong₂ _⊞_ (proj₂ (comb-cat (hcat A B) Z1 l₁) k) (proj₂ (comb-cat (hcat Z2 C) D l₂) k))
    eqA : ∀ j → u j ≡ comb l₁ A j
    eqA j = trans (trans (sym (trans (lookup-++ˡ (u ++ (λ _ → 0#)) _ (j ↑ˡ b)) (lookup-++ˡ u _ j))) (eq _))
      (trans (left-col (j ↑ˡ b)) (trans (cong₂ _⊞_ (proj₁ (comb-cat A B l₁) j) (trans (proj₁ (comb-cat Z2 C l₂) j) (zero-comb l₂ j)))
        (+-identityʳ _)))
    eqB : ∀ j → 0# ≡ comb l₁ B j ⊞ v j
    eqB j = trans (sym (trans (lookup-++ˡ (u ++ (λ _ → 0#)) _ (a ↑ʳ j)) (lookup-++ʳ u _ j))) (trans (eq _)
      (trans (left-col (a ↑ʳ j)) (cong₂ _⊞_ (proj₂ (comb-cat A B l₁) j) (proj₂ (comb-cat Z2 C l₂) j))))
    eqD : ∀ k → - w k ≡ comb l₂ D k
    eqD k = trans (sym (lookup-++ʳ (u ++ (λ _ → 0#)) _ k)) (trans (eq _)
      (trans (right-col k) (trans (cong (_⊞ comb l₂ D k) (zero-comb l₁ k)) (+-identityˡ _))))
    wR : DualWitness A B u v
    wR = l₁ , eqA , (λ j → eq-neg _ _ (sym (eqB j)))
    wS : DualWitness C D v w
    wS = l₂ , (λ j → refl) , (λ k → trans (sym (eqD k)) refl)
  ... | inj₂ (w′ , kw , sep) = ⊥-elim (sep zero-pairing)
    where
    x : Row a
    x j = w′ ((j ↑ˡ b) ↑ˡ c)
    y : Row b
    y j = w′ ((a ↑ʳ j) ↑ˡ c)
    z : Row c
    z j = w′ ((a ℕ.+ b) ↑ʳ j)
    w₁ : Row (a ℕ.+ b)
    w₁ j = w′ (j ↑ˡ c)
    T₁′ = hcat (hcat A B) Z1
    T₂′ = hcat (hcat Z2 C) D
    k₁ : Kernel T₁′ w′
    k₁ = stack-top _ _ w′ kw
    k₂ : Kernel T₂′ w′
    k₂ = stack-bottom _ _ w′ kw
    r : Rel A B x y
    r i = trans (sym (+-identityʳ _)) (trans (cong (λ t → (dot (A i) x ⊞ dot (B i) y) ⊞ t) (sym (Image.dot-zeroRow (Z1 i) z (λ _ → refl)))) e)
      where
      e = trans (sym (cong₂ _⊞_ (dot-cat A B i w₁) (refl {x = dot (Z1 i) z}))) (trans (sym (dot-cat (hcat A B) Z1 i w′)) (k₁ i))
    s : Rel C D y z
    s i = trans (cong (_⊞ dot (D i) z) (trans (sym (+-identityˡ _)) (cong (_⊞ dot (C i) y) (sym (Image.dot-zeroRow (Z2 i) x (λ _ → refl)))))) e
      where
      e = trans (sym (cong₂ _⊞_ (dot-cat Z2 C i w₁) (refl {x = dot (D i) z}))) (trans (sym (dot-cat (hcat Z2 C) D i w′)) (k₂ i))
    zero-pairing : dot (g u w) w′ ≡ 0#
    zero-pairing = trans (dot-++ (u ++ (λ _ → 0#)) (λ j → - w j) w′)
      (trans (cong₂ _⊞_ (trans (dot-++ u (λ _ → 0#) w₁) (cong₂ _⊞_ refl (Image.dot-zeroRow (λ _ → 0#) y (λ _ → refl))))
                        (trans (dot-sym (λ j → - w j) z) (dot-neg z w)))
        (trans (cong (λ t → (t ⊞ 0#) ⊞ - dot z w) (trans (dot-sym u x) (d x z (y , r , s))))
          (trans (cong (_⊞ - dot z w) (+-identityʳ _)) (-‿inverseʳ (dot z w)))))
