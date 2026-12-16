{-# OPTIONS --safe --without-K #-}
-- Tensor products of level-triangular matrices (the bounded form of `LinearAlgebra.LevelTriangular`).
-- Let A (levels ℓ₁) and B (levels ℓ₂) be block lower-triangular with injective diagonal blocks. Give a pair (j, l) the
-- level ℓ₁ j + ℓ₂ l. If Σ_{j,l} A i j · B k l · v j l = 0 for every row (i, k) of level below N, then v j l = 0 for
-- every (j, l) of level below N.
-- Proof: strong induction on the level L. Rows of level L = L₁ + L₂ only see columns of levels (L₁, L₂) (a smaller
-- column level vanishes by induction, a larger one is killed by the triangularity of A or B). Injectivity of the
-- diagonal block of B for each fixed j, then of A for each fixed k, gives v j l = 0 at levels (L₁, L₂).
-- Iterating gives the m-fold tensor power; the level of a multi-index is the sum of the coordinate levels.
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.LevelTriangularTensor {c ℓr} (R : CommutativeRing c ℓr) where

open import Level using (_⊔_)
open CommutativeRing R using (Carrier; _≈_; _*_; 0#; refl; sym; trans; semiring; zeroʳ; zeroˡ; *-assoc) renaming (*-cong to *-cong)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; *-distribˡ-sum)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _+_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Product using (_×-dec_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as ≡

keep : ∀ {P : Set} → Dec P → Carrier → Carrier
keep (yes _) x = x
keep (no _) x = 0#

-- x if the level of the index equals L, else 0.
at-level : ∀ {n} (level : Fin n → ℕ) (L : ℕ) (p : Fin n) → Carrier → Carrier
at-level level L p x = keep (level p NP.≟ L) x

at-level-eq : ∀ {n} (level : Fin n → ℕ) L p x → level p ≡.≡ L → at-level level L p x ≈ x
at-level-eq level L p x e = go (level p NP.≟ L)
  where
  go : (d : Dec (level p ≡.≡ L)) → keep d x ≈ x
  go (yes _) = refl
  go (no ne) = ⊥-elim (ne e)

at-level-ne : ∀ {n} (level : Fin n → ℕ) L p x → level p ≡.≢ L → at-level level L p x ≈ 0#
at-level-ne level L p x ne = go (level p NP.≟ L)
  where
  go : (d : Dec (level p ≡.≡ L)) → keep d x ≈ 0#
  go (yes e) = ⊥-elim (ne e)
  go (no _) = refl

module _ {m p : ℕ} (A : Matrix m m) (ℓ₁ : Fin m → ℕ) (B : Matrix p p) (ℓ₂ : Fin p → ℕ)
         (triA : Triangular A ℓ₁) (triB : Triangular B ℓ₂) (N : ℕ)
         (diagA : ∀ L → L < N → DiagonalInjective A ℓ₁ L) (diagB : ∀ L → L < N → DiagonalInjective B ℓ₂ L) where

  tensor-injective-below : ∀ (v : Fin m → Fin p → Carrier) →
    (∀ i k → ℓ₁ i + ℓ₂ k < N → sum (λ j → sum (λ l → A i j * B k l * v j l)) ≈ 0#) →
    ∀ j l → ℓ₁ j + ℓ₂ l < N → v j l ≈ 0#
  tensor-injective-below v rows j l lt = below (suc (ℓ₁ j + ℓ₂ l)) lt j l (NP.n<1+n _)
    where
    pair-zero : ∀ L → L < N → (∀ j l → ℓ₁ j + ℓ₂ l < L → v j l ≈ 0#) → ∀ j l → L ≡.≡ ℓ₁ j + ℓ₂ l → v j l ≈ 0#
    pair-zero L L<N ih j₀ l₀ eq = trans (sym (v′-on j₀ l₀ ≡.refl ≡.refl)) (diagB L₂ L₂<N (λ l → v′ j₀ l) (λ q ne → v′-off₂ j₀ q ne) (λ k ek → zz k ek j₀) l₀)
      where
      L₁ = ℓ₁ j₀
      L₂ = ℓ₂ l₀
      L₁<N : L₁ < N
      L₁<N = NP.≤-<-trans (NP.m≤m+n L₁ L₂) (≡.subst (_< N) eq L<N)
      L₂<N : L₂ < N
      L₂<N = NP.≤-<-trans (NP.m≤n+m L₂ L₁) (≡.subst (_< N) eq L<N)
      -- v restricted to the level pair (L₁, L₂).
      v′ : Fin m → Fin p → Carrier
      v′ j l = keep (ℓ₁ j NP.≟ L₁ ×-dec ℓ₂ l NP.≟ L₂) (v j l)
      v′-on : ∀ j l → ℓ₁ j ≡.≡ L₁ → ℓ₂ l ≡.≡ L₂ → v′ j l ≈ v j l
      v′-on j l e₁ e₂ = go (ℓ₁ j NP.≟ L₁ ×-dec ℓ₂ l NP.≟ L₂)
        where go : (d : Dec (ℓ₁ j ≡.≡ L₁ × ℓ₂ l ≡.≡ L₂)) → keep d (v j l) ≈ v j l
              go (yes _) = refl
              go (no ne) = ⊥-elim (ne (e₁ , e₂))
      v′-off : ∀ j l → (ℓ₁ j ≡.≡ L₁ × ℓ₂ l ≡.≡ L₂ → ⊥) → v′ j l ≈ 0#
      v′-off j l ne = go (ℓ₁ j NP.≟ L₁ ×-dec ℓ₂ l NP.≟ L₂)
        where go : (d : Dec (ℓ₁ j ≡.≡ L₁ × ℓ₂ l ≡.≡ L₂)) → keep d (v j l) ≈ 0#
              go (yes e) = ⊥-elim (ne e)
              go (no _) = refl
      v′-off₁ : ∀ j l → ℓ₁ j ≡.≢ L₁ → v′ j l ≈ 0#
      v′-off₁ j l ne = v′-off j l (λ e → ne (proj₁ e))
      v′-off₂ : ∀ j l → ℓ₂ l ≡.≢ L₂ → v′ j l ≈ 0#
      v′-off₂ j l ne = v′-off j l (λ e → ne (proj₂ e))
      -- Off the level pair, the term of a row of levels (L₁, L₂) vanishes.
      tiny : ∀ i k j l → ℓ₁ j + ℓ₂ l < L₁ + L₂ → A i j * B k l * v j l ≈ 0#
      tiny i k j l lt = trans (*-cong refl (ih j l (≡.subst (ℓ₁ j + ℓ₂ l <_) (≡.sym eq) lt))) (zeroʳ _)
      kill : ∀ i k → ℓ₁ i ≡.≡ L₁ → ℓ₂ k ≡.≡ L₂ → ∀ j l → (ℓ₁ j ≡.≡ L₁ × ℓ₂ l ≡.≡ L₂ → ⊥) → A i j * B k l * v j l ≈ 0#
      kill i k ei ek j l ne with NP.<-cmp (ℓ₁ j) L₁ | NP.<-cmp (ℓ₂ l) L₂
      ... | tri> _ _ g | _ = trans (*-cong (*-cong (triA i j (≡.subst (_< ℓ₁ j) (≡.sym ei) g)) refl) refl) (trans (*-cong (zeroˡ _) refl) (zeroˡ _))
      ... | _ | tri> _ _ g = trans (*-cong (*-cong refl (triB k l (≡.subst (_< ℓ₂ l) (≡.sym ek) g))) refl) (trans (*-cong (zeroʳ _) refl) (zeroˡ _))
      ... | tri< a _ _ | tri< b _ _ = tiny i k j l (NP.+-mono-< a b)
      ... | tri< a _ _ | tri≈ _ b _ = tiny i k j l (NP.+-mono-<-≤ a (NP.≤-reflexive b))
      ... | tri≈ _ a _ | tri< b _ _ = tiny i k j l (NP.+-mono-≤-< (NP.≤-reflexive a) b)
      ... | tri≈ _ a _ | tri≈ _ b _ = ⊥-elim (ne (a , b))
      L≡ : L₁ + L₂ ≡.≡ L
      L≡ = ≡.sym eq
      termeq : ∀ i k → ℓ₁ i ≡.≡ L₁ → ℓ₂ k ≡.≡ L₂ → ∀ j l → A i j * B k l * v′ j l ≈ A i j * B k l * v j l
      termeq i k ei ek j l = cases (ℓ₁ j NP.≟ L₁) (ℓ₂ l NP.≟ L₂)
        where
        cases : Dec (ℓ₁ j ≡.≡ L₁) → Dec (ℓ₂ l ≡.≡ L₂) → A i j * B k l * v′ j l ≈ A i j * B k l * v j l
        cases (yes a) (yes b) = *-cong refl (v′-on j l a b)
        cases (no a) _ = trans (*-cong refl (v′-off₁ j l a)) (trans (zeroʳ _) (sym (kill i k ei ek j l (λ e → a (proj₁ e)))))
        cases (yes _) (no b) = trans (*-cong refl (v′-off₂ j l b)) (trans (zeroʳ _) (sym (kill i k ei ek j l (λ e → b (proj₂ e)))))
      rowsum : ∀ i k → ℓ₁ i ≡.≡ L₁ → ℓ₂ k ≡.≡ L₂ → sum (λ j → sum (λ l → A i j * B k l * v′ j l)) ≈ 0#
      rowsum i k ei ek = trans (sum-cong-≋ (λ j → sum-cong-≋ (λ l → termeq i k ei ek j l)))
        (rows i k (≡.subst (_< N) (≡.sym (≡.cong₂ _+_ ei ek)) (≡.subst (_< N) (≡.sym L≡) L<N)))
      sum-zero : ∀ {n} (f : Fin n → Carrier) → (∀ q → f q ≈ 0#) → sum f ≈ 0#
      sum-zero {zero} f z = refl
      sum-zero {suc n} f z = trans (CommutativeRing.+-cong R (z _) (sum-zero (λ q → f (Fin.suc q)) (λ q → z _))) (CommutativeRing.+-identityˡ R 0#)
      z′ : Fin p → Fin m → Carrier
      z′ k j = sum (λ l → B k l * v′ j l)
      zz : ∀ k → ℓ₂ k ≡.≡ L₂ → ∀ j → z′ k j ≈ 0#
      zz k ek = diagA L₁ L₁<N (z′ k) off img
        where
        off : ∀ q → ℓ₁ q ≡.≢ L₁ → z′ k q ≈ 0#
        off q ne = sum-zero _ (λ l → trans (*-cong refl (v′-off₁ q l ne)) (zeroʳ _))
        img : ∀ i → ℓ₁ i ≡.≡ L₁ → sum (λ j → A i j * z′ k j) ≈ 0#
        img i ei = trans (sum-cong-≋ (λ j → trans (*-distribˡ-sum (A i j) (λ l → B k l * v′ j l))
                     (sum-cong-≋ (λ l → sym (*-assoc (A i j) (B k l) (v′ j l))))))
                   (rowsum i k ei ek)

    step : ∀ L → L < N → (∀ j l → ℓ₁ j + ℓ₂ l < L → v j l ≈ 0#) → ∀ j l → ℓ₁ j + ℓ₂ l < suc L → v j l ≈ 0#
    step L L<N ih j l lt′ with NP.<-cmp (ℓ₁ j + ℓ₂ l) L
    ... | tri< a _ _ = ih j l a
    ... | tri≈ _ eq _ = pair-zero L L<N ih j l (≡.sym eq) 
    ... | tri> _ _ b = ⊥-elim (NP.≤⇒≯ (NP.≤-pred lt′) b)

    below : ∀ L → L ≤ N → ∀ j l → ℓ₁ j + ℓ₂ l < L → v j l ≈ 0#
    below zero _ j l ()
    below (suc L) le = step L le (below L (NP.<⇒≤ le))
