{-# OPTIONS --safe --without-K #-}
-- Norm and trace do not depend on the basis.
--
-- Let f_j = Σ_i P_ij e_i be a new basis, with Q·P = I = P·Q. The table in the new basis (`change`) has
--   M′ a = Q · M(P a) · P              (`M-change`),
-- hence N′ a = N(P a) and Tr′ a = Tr(P a)  (`norm-change`, `trace-change`).
-- The discriminant changes by det(P)² (`Algebra.FiniteFree.Discriminant`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter VI, §5 and Chapter XIV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraNormBasis {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; delta-left; delta-right; ·-assoc; ·-cong; ·-identityʳ; ≋-trans; ≋-sym; ≋-refl)
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.Trace commutativeSemiring using (tr; tr-cong; tr-cyclic)
open import Algebra.FiniteFree R
open import Algebra.FreeAlgebraNormProduct R

-- det(Q A P) = det A and tr(Q A P) = tr A when P Q = I.
module Similar {n : ℕ} (P Q : Matrix n n) (PQ : (P · Q) ≋ I) where

  det-similar : (A : Matrix n n) → det (Q · A · P) ≈ det A
  det-similar A = begin
    det (Q · A · P)          ≈⟨ det-mul (Q · A) P ⟩
    det (Q · A) * det P      ≈⟨ *-congʳ (det-mul Q A) ⟩
    det Q * det A * det P    ≈⟨ trans (*-congʳ (*-comm _ _)) (*-assoc _ _ _) ⟩
    det A * (det Q * det P)  ≈⟨ *-congˡ (trans (*-comm _ _) (trans (sym (det-mul P Q)) (trans (det-cong PQ) (det-identity n)))) ⟩
    det A * 1#               ≈⟨ *-identityʳ _ ⟩
    det A                    ∎

  trace-similar : (A : Matrix n n) → tr (Q · A · P) ≈ tr A
  trace-similar A = trans (tr-cyclic (Q · A) P) (tr-cong
    (≋-trans (≋-sym (·-assoc P Q A)) (≋-trans (·-cong PQ (≋-refl {A = A})) (identityˡ′ A))))
    where
    identityˡ′ : (B : Matrix n n) → (I · B) ≋ B
    identityˡ′ B i j = delta-left i (λ k → B k j)

module _ {n : ℕ} (T : Table n) (P Q : Matrix n n) (QP : (Q · P) ≋ I) (PQ : (P · Q) ≋ I) where
  open Table T
  open Similar P Q PQ

  -- Matrix–vector product.
  infixr 7 _▹_
  _▹_ : Matrix n n → El n → El n
  (A ▹ x) i = sum {n} (λ j → A i j * x j)

  private
    ▹-cong : (A : Matrix n n) {x y : El n} → (∀ i → x i ≈ y i) → ∀ i → (A ▹ x) i ≈ (A ▹ y) i
    ▹-cong A e i = sum-cong-≋ {n} (λ j → *-congˡ (e j))

    ▹-· : (A B : Matrix n n) (x : El n) → ∀ i → (A ▹ B ▹ x) i ≈ ((A · B) ▹ x) i
    ▹-· A B x i = begin
      sum {n} (λ j → A i j * sum {n} (λ l → B j l * x l))
        ≈⟨ sum-cong-≋ {n} (λ j → *-distribˡ-sum {n} (A i j) (λ l → B j l * x l)) ⟩
      sum {n} (λ j → sum {n} (λ l → A i j * (B j l * x l)))
        ≈⟨ ∑-comm {n} {n} (λ j l → A i j * (B j l * x l)) ⟩
      sum {n} (λ l → sum {n} (λ j → A i j * (B j l * x l)))
        ≈⟨ sum-cong-≋ {n} (λ l → trans (sum-cong-≋ {n} (λ j → sym (*-assoc _ _ _))) (sym (*-distribʳ-sum {n} (x l) (λ j → A i j * B j l)))) ⟩
      sum {n} (λ l → (A · B) i l * x l) ∎

    ▹-inverse : (A B : Matrix n n) → (A · B) ≋ I → (x : El n) → ∀ i → (A ▹ B ▹ x) i ≈ x i
    ▹-inverse A B e x i = trans (▹-· A B x i) (trans (sum-cong-≋ {n} (λ j → *-congʳ (e i j))) (delta-left i x))

    M′ : El n → Matrix n n
    M′ a = Q · M T (P ▹ a) · P

    _⋆_ : El n → El n → El n
    x ⋆ y = Q ▹ _⊙_ T (P ▹ x) (P ▹ y)

    ⋆-matrix : ∀ x y k → (x ⋆ y) k ≈ (M′ x ▹ y) k
    ⋆-matrix x y k = trans (▹-· Q (M T (P ▹ x)) (P ▹ y) k) (▹-· (Q · M T (P ▹ x)) P y k)

    ⋆-cong : ∀ {a a′ b b′ : El n} → (∀ i → a i ≈ a′ i) → (∀ i → b i ≈ b′ i) → ∀ k → (a ⋆ b) k ≈ (a′ ⋆ b′) k
    ⋆-cong e f = ▹-cong Q (⊙-cong T (▹-cong P e) (▹-cong P f))

    ⋆-comm : ∀ a b k → (a ⋆ b) k ≈ (b ⋆ a) k
    ⋆-comm a b = ▹-cong Q (⊙-comm T (P ▹ a) (P ▹ b))

    ⋆-assoc : ∀ a b d k → ((a ⋆ b) ⋆ d) k ≈ (a ⋆ (b ⋆ d)) k
    ⋆-assoc a b d = ▹-cong Q λ i → begin
      _⊙_ T (P ▹ Q ▹ _⊙_ T (P ▹ a) (P ▹ b)) (P ▹ d) i  ≈⟨ ⊙-cong T (▹-inverse P Q PQ _) (λ _ → refl) i ⟩
      _⊙_ T (_⊙_ T (P ▹ a) (P ▹ b)) (P ▹ d) i          ≈⟨ ⊙-assoc T (P ▹ a) (P ▹ b) (P ▹ d) i ⟩
      _⊙_ T (P ▹ a) (_⊙_ T (P ▹ b) (P ▹ d)) i          ≈⟨ ⊙-cong T (λ _ → refl) (▹-inverse P Q PQ _) i ⟨
      _⊙_ T (P ▹ a) (P ▹ Q ▹ _⊙_ T (P ▹ b) (P ▹ d)) i  ∎

    u : El n
    u = Q ▹ one

    ⋆-identity : ∀ a k → (u ⋆ a) k ≈ a k
    ⋆-identity a k = trans (▹-cong Q (λ i → trans (⊙-cong T (▹-inverse P Q PQ one) (λ _ → refl) i) (⊙-identityˡ T (P ▹ a) i)) k)
      (▹-inverse Q P QP a k)

    P▹-linear : ∀ (x : El n) l → (P ▹ x) l ≈ sum {n} (λ i → x i * (P ▹ (λ j → I j i)) l)
    P▹-linear x l = sum-cong-≋ {n} (λ i → trans (*-comm _ _) (*-congˡ (sym (column i))))
      where
      column : ∀ i → (P ▹ (λ j → I j i)) l ≈ P l i
      column i = trans (·-identityʳ P l i) refl

    M′-linear : ∀ x k j → M′ x k j ≈ sum {n} (λ i → x i * M′ (λ l → I l i) k j)
    M′-linear x k j = begin
      sum {n} (λ t → sum {n} (λ s → Q k s * M T (P ▹ x) s t) * P t j)
        ≈⟨ sum-cong-≋ {n} (λ t → *-congʳ (sum-cong-≋ {n} (λ s → trans (*-congˡ (M-lin s t)) (*-distribˡ-sum {n} (Q k s) _)))) ⟩
      sum {n} (λ t → sum {n} (λ s → sum {n} (λ i → Q k s * (x i * N i s t))) * P t j)
        ≈⟨ sum-cong-≋ {n} (λ t → *-congʳ (∑-comm {n} {n} (λ s i → Q k s * (x i * N i s t)))) ⟩
      sum {n} (λ t → sum {n} (λ i → sum {n} (λ s → Q k s * (x i * N i s t))) * P t j)
        ≈⟨ sum-cong-≋ {n} (λ t → trans (*-congʳ (sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n} (λ s → x∙yz (Q k s) (x i) (N i s t))) (sym (*-distribˡ-sum {n} (x i) _)))))
             (*-distribʳ-sum {n} (P t j) _)) ⟩
      sum {n} (λ t → sum {n} (λ i → x i * (Q · M T (P ▹ (λ l → I l i))) k t * P t j))
        ≈⟨ ∑-comm {n} {n} (λ t i → x i * (Q · M T (P ▹ (λ l → I l i))) k t * P t j) ⟩
      sum {n} (λ i → sum {n} (λ t → x i * (Q · M T (P ▹ (λ l → I l i))) k t * P t j))
        ≈⟨ sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n} (λ t → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} (x i) _))) ⟩
      sum {n} (λ i → x i * M′ (λ l → I l i) k j) ∎
      where
      open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
      x∙yz = x∙yz≈y∙xz
      N : Fin n → Matrix n n
      N i = M T (P ▹ (λ l → I l i))
      M-lin : ∀ s t → M T (P ▹ x) s t ≈ sum {n} (λ i → x i * N i s t)
      M-lin s t = begin
        sum {n} (λ l → (P ▹ x) l * c-const l t s)
          ≈⟨ sum-cong-≋ {n} (λ l → trans (*-congʳ (P▹-linear x l)) (*-distribʳ-sum {n} (c-const l t s) _)) ⟩
        sum {n} (λ l → sum {n} (λ i → x i * (P ▹ (λ j → I j i)) l * c-const l t s))
          ≈⟨ ∑-comm {n} {n} (λ l i → x i * (P ▹ (λ j → I j i)) l * c-const l t s) ⟩
        sum {n} (λ i → sum {n} (λ l → x i * (P ▹ (λ j → I j i)) l * c-const l t s))
          ≈⟨ sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n} (λ l → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} (x i) _))) ⟩
        sum {n} (λ i → x i * N i s t) ∎

    ⋆-linear : ∀ x y k → (x ⋆ y) k ≈ sum {n} (λ i → x i * ((λ j → I j i) ⋆ y) k)
    ⋆-linear x y k = begin
      (x ⋆ y) k
        ≈⟨ ⋆-matrix x y k ⟩
      sum {n} (λ j → M′ x k j * y j)
        ≈⟨ sum-cong-≋ {n} (λ j → trans (*-congʳ (M′-linear x k j)) (*-distribʳ-sum {n} (y j) _)) ⟩
      sum {n} (λ j → sum {n} (λ i → x i * M′ (λ l → I l i) k j * y j))
        ≈⟨ ∑-comm {n} {n} (λ j i → x i * M′ (λ l → I l i) k j * y j) ⟩
      sum {n} (λ i → sum {n} (λ j → x i * M′ (λ l → I l i) k j * y j))
        ≈⟨ sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n} (λ j → *-assoc _ _ _)) (trans (sym (*-distribˡ-sum {n} (x i) _)) (*-congˡ (sym (⋆-matrix (λ l → I l i) y k))))) ⟩
      sum {n} (λ i → x i * ((λ j → I j i) ⋆ y) k) ∎

  open Product _⋆_ u ⋆-cong ⋆-linear ⋆-comm ⋆-assoc ⋆-identity

  -- The algebra in the new coordinates.
  change : Table n
  change = table

  change-⊙ : ∀ a b k → _⊙_ change a b k ≈ (Q ▹ _⊙_ T (P ▹ a) (P ▹ b)) k
  change-⊙ = table-⊙

  M-change : ∀ a → M change a ≋ (Q · M T (P ▹ a) · P)
  M-change a k j = begin
    M change a k j                ≈⟨ table-M a k j ⟩
    (a ⋆ (λ i → I i j)) k        ≈⟨ ⋆-matrix a _ k ⟩
    (M′ a · I) k j                ≈⟨ ·-identityʳ (M′ a) k j ⟩
    M′ a k j                      ∎

  norm-change : ∀ a → norm change a ≈ norm T (P ▹ a)
  norm-change a = trans (det-cong (M-change a)) (det-similar (M T (P ▹ a)))

  trace-change : ∀ a → trace change a ≈ trace T (P ▹ a)
  trace-change a = trans (tr-cong (M-change a)) (trace-similar (M T (P ▹ a)))
