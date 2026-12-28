{-# OPTIONS --safe --without-K #-}

-- The matrix multiplication tensor ⟨n,m,p⟩.
--
-- It has the entry δ(j,j′) δ(i,i′) δ(k,k′) at ((i,j) , (j′,k) , (i′,k′)).
--   `mul-mm`        its bilinear map is the product of an n×m and an m×p matrix
--   `mm-restricts`  ⟨n,m,p⟩ ⊗ ⟨n′,m′,p′⟩ ≥ ⟨nn′,mm′,pp′⟩, by renaming the coordinates
--   `mm-kron`       hence rank bounds r and s give the bound r s for the block product
--   `mm-power`      rank ⟨n,n,n⟩ ≤ r gives rank ⟨nᵏ,nᵏ,nᵏ⟩ ≤ rᵏ
--   `mm-algorithm`  a decomposition into r pure tensors multiplies matrices with r products
-- Reference: M. Bläser, Fast Matrix Multiplication, Theory of Computing Graduate
-- Surveys 5 (2013), https://doi.org/10.4086/toc.gs.2013.005
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.MatrixMultiplication {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial; x∙yz≈y∙xz)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; uncurry)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Matrix.Kronecker R using (sum-combine; I-combine; delta-right)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Bilinear R
open import Tensor.Decomposition R
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open import Tensor.Rank R
open import Tensor.Reindex R
open import Tensor.Restriction R
open Ops R using (kron)

private variable
  n m p n′ m′ p′ r s : ℕ

cell : Fin n × Fin m → Fin m × Fin p → Fin n × Fin p → Carrier
cell (i , j) (j′ , k) (i′ , k′) = I j j′ * (I i i′ * I k k′)

mm : ∀ n m p → Tensor₃ (n ℕ.* m) (m ℕ.* p) (n ℕ.* p)
mm n m p (x , y , z , tt) = cell (remQuot {n} m x) (remQuot {m} p y) (remQuot {n} p z)

------------------------------------------------------------------------
-- The bilinear map is matrix multiplication

vec : Matrix n m → Vector (n ℕ.* m)
vec {n} {m} X x = uncurry X (remQuot {n} m x)

private
  cong₃ : ∀ {a b d e} {A : Set a} {B : Set b} {D : Set d} {E : Set e} (f : A → B → D → E) {x x′ y y′ z z′} →
    x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
  cong₃ f ≡.refl ≡.refl ≡.refl = ≡.refl

  mm-combine : ∀ (i : Fin n) (j j′ : Fin m) (k : Fin p) i′ k′ →
    mm n m p (combine i j , combine j′ k , combine i′ k′ , tt) ≡ cell (i , j) (j′ , k) (i′ , k′)
  mm-combine i j j′ k i′ k′ = cong₃ cell (remQuot-combine i j) (remQuot-combine j′ k) (remQuot-combine i′ k′)

  vec-combine : ∀ (X : Matrix n m) i j → vec X (combine i j) ≡ X i j
  vec-combine X i j = ≡.cong (uncurry X) (remQuot-combine i j)

  -- Multiplying by row j of Y.
  row : ∀ (Y : Matrix m p) (i′ : Fin n) j i k →
    sum (λ y → vec Y y * mm n m p (combine i′ j , y , combine i k , tt)) ≈ I i′ i * Y j k
  row {m} {p} {n} Y i′ j i k = begin
    sum (λ y → vec Y y * mm n m p (combine i′ j , y , combine i k , tt))
      ≈⟨ sum-combine m {p} _ ⟩
    sum {m} (λ j′ → sum {p} (λ k′ → vec Y (combine j′ k′) * mm n m p (combine i′ j , combine j′ k′ , combine i k , tt)))
      ≈⟨ sum-cong-≋ {m} (λ j′ → sum-cong-≋ {p} λ k′ → trans
           (reflexive (≡.cong₂ _*_ (vec-combine Y j′ k′) (mm-combine i′ j j′ k′ i k)))
           (trans (x∙yz≈y∙xz _ _ _) (*-cong refl (x∙yz≈y∙xz _ _ _)))) ⟩
    sum {m} (λ j′ → sum {p} (λ k′ → I j j′ * (I i′ i * (Y j′ k′ * I k′ k))))
      ≈⟨ sum-cong-≋ {m} (λ j′ → trans (*-cong refl (*-distribˡ-sum {p} _ _)) (*-distribˡ-sum {p} _ _)) ⟨
    sum (λ j′ → I j j′ * (I i′ i * sum (λ k′ → Y j′ k′ * I k′ k)))
      ≈⟨ delta-left j (λ j′ → I i′ i * sum (λ k′ → Y j′ k′ * I k′ k)) ⟩
    I i′ i * sum (λ k′ → Y j k′ * I k′ k)
      ≈⟨ *-cong refl (delta-right k (Y j)) ⟩
    I i′ i * Y j k ∎

mul-mm : ∀ (X : Matrix n m) (Y : Matrix m p) i k → mul (mm n m p) (vec X) (vec Y) (combine i k) ≈ (X · Y) i k
mul-mm {n} {m} {p} X Y i k = begin
  mul (mm n m p) (vec X) (vec Y) (combine i k)
    ≈⟨ sum-combine n {m} _ ⟩
  sum {n} (λ i′ → sum {m} (λ j → vec X (combine i′ j) * sum {m ℕ.* p} (λ y → vec Y y * mm n m p (combine i′ j , y , combine i k , tt))))
    ≈⟨ sum-cong-≋ {n} (λ i′ → sum-cong-≋ {m} λ j → trans
         (*-cong (reflexive (vec-combine X i′ j)) (row Y i′ j i k))
         (trans (*-cong refl (*-comm _ _)) (sym (*-assoc _ _ _)))) ⟩
  sum {n} (λ i′ → sum {m} (λ j → (X i′ j * Y j k) * I i′ i))
    ≈⟨ sum-cong-≋ {n} (λ i′ → *-distribʳ-sum {m} _ _) ⟨
  sum (λ i′ → (X · Y) i′ k * I i′ i)
    ≈⟨ delta-right i (λ i′ → (X · Y) i′ k) ⟩
  (X · Y) i k ∎

mm-algorithm : (e : Exact (mm n m p) r) → let open Algorithm (exact⇒algorithm e) in ∀ (X : Matrix n m) (Y : Matrix m p) i k →
  (X · Y) i k ≈ sum (λ ρ → (dot (vec X) (left ρ) * dot (vec Y) (right ρ)) * output ρ (combine i k))
mm-algorithm e X Y i k = trans (sym (mul-mm X Y i k)) (Algorithm.sound (exact⇒algorithm e) (vec X) (vec Y) (combine i k))

------------------------------------------------------------------------
-- Products of matrix multiplication tensors

private
  Pairs : ℕ → ℕ → ℕ → ℕ → Set
  Pairs a b a′ b′ = (Fin a × Fin b) × (Fin a′ × Fin b′)

  -- ((i , i′) , (j , j′)) ↦ ((i , j) , (i′ , j′))
  exchange : ∀ a a′ b b′ → Fin ((a ℕ.* a′) ℕ.* (b ℕ.* b′)) → Pairs a b a′ b′
  exchange a a′ b b′ x =
    let i , j = remQuot {a ℕ.* a′} (b ℕ.* b′) x
        i₁ , i₂ = remQuot {a} a′ i
        j₁ , j₂ = remQuot {b} b′ j
    in (i₁ , j₁) , (i₂ , j₂)

  join : ∀ {a b a′ b′} → Pairs a b a′ b′ → Fin ((a ℕ.* b) ℕ.* (a′ ℕ.* b′))
  join (u , v) = combine (uncurry combine u) (uncurry combine v)

  split : ∀ a b a′ b′ → Fin ((a ℕ.* b) ℕ.* (a′ ℕ.* b′)) → Pairs a b a′ b′
  split a b a′ b′ x = let u , v = remQuot {a ℕ.* b} (a′ ℕ.* b′) x in remQuot {a} b u , remQuot {a′} b′ v

  split-join : ∀ a b a′ b′ (q : Pairs a b a′ b′) → split a b a′ b′ (join q) ≡ q
  split-join a b a′ b′ ((i , j) , (i′ , j′)) = ≡.trans
    (≡.cong (λ (u , v) → remQuot {a} b u , remQuot {a′} b′ v) (remQuot-combine {a ℕ.* b} (combine i j) (combine i′ j′)))
    (≡.cong₂ _,_ (remQuot-combine i j) (remQuot-combine i′ j′))

  I-split : ∀ a a′ (i j : Fin (a ℕ.* a′)) →
    I i j ≈ I (proj₁ (remQuot {a} a′ i)) (proj₁ (remQuot {a} a′ j)) *
      I (proj₂ (remQuot {a} a′ i)) (proj₂ (remQuot {a} a′ j))
  I-split a a′ i j = trans (reflexive (≡.sym (≡.cong₂ I (combine-remQuot {a} a′ i) (combine-remQuot {a} a′ j)))) (I-combine (proj₁ (remQuot {a} a′ i)) (proj₁ (remQuot {a} a′ j)) (proj₂ (remQuot {a} a′ i)) (proj₂ (remQuot {a} a′ j)))

  cell² : Pairs n m n′ m′ → Pairs m p m′ p′ → Pairs n p n′ p′ → Carrier
  cell² (x , x′) (y , y′) (z , z′) = cell x y z * cell x′ y′ z′

  zip : ∀ n m p n′ m′ p′ → Zip ℕ._*_ (n ℕ.* m ∷ m ℕ.* p ∷ n ℕ.* p ∷ []) (n′ ℕ.* m′ ∷ m′ ℕ.* p′ ∷ n′ ℕ.* p′ ∷ [])
    ((n ℕ.* m) ℕ.* (n′ ℕ.* m′) ∷ (m ℕ.* p) ℕ.* (m′ ℕ.* p′) ∷ (n ℕ.* p) ℕ.* (n′ ℕ.* p′) ∷ [])
  zip n m p n′ m′ p′ = leg (leg (leg end))

mm-restricts : ∀ n m p n′ m′ p′ → Restricts (kron (zip n m p n′ m′ p′) (mm n m p) (mm n′ m′ p′)) (mm (n ℕ.* n′) (m ℕ.* m′) (p ℕ.* p′))
mm-restricts n m p n′ m′ p′ = restricts-congʳ entries (restricts-pull σs (kron (zip n m p n′ m′ p′) (mm n m p) (mm n′ m′ p′)))
  where
  σ : ∀ a a′ b b′ → Fin ((a ℕ.* a′) ℕ.* (b ℕ.* b′)) → Fin ((a ℕ.* b) ℕ.* (a′ ℕ.* b′))
  σ a a′ b b′ x = join {a} {b} {a′} {b′} (exchange a a′ b b′ x)
  σs = σ n n′ m m′ ∷ σ m m′ p p′ ∷ σ n n′ p p′ ∷ []
  entries : kron (zip n m p n′ m′ p′) (mm n m p) (mm n′ m′ p′) ∘ at σs ≈ᵗ mm (n ℕ.* n′) (m ℕ.* m′) (p ℕ.* p′)
  entries (x , y , z , tt) = trans
    (reflexive (cong₃ (cell² {n} {m} {n′} {m′} {p} {p′}) (split-join n m n′ m′ (exchange n n′ m m′ x)) (split-join m p m′ p′ (exchange m m′ p p′ y)) (split-join n p n′ p′ (exchange n n′ p p′ z))))
    (sym (trans (*-cong (I-split m m′ _ _) (trans (*-cong (I-split n n′ _ _) (I-split p p′ _ _)) (medial _ _ _ _))) (medial _ _ _ _)))

mm-kron : Exact (mm n m p) r → Exact (mm n′ m′ p′) s → Exact (mm (n ℕ.* n′) (m ℕ.* m′) (p ℕ.* p′)) (r ℕ.* s)
mm-kron {n} {m} {p} {n′ = n′} {m′} {p′} e f = exact-restricts (mm-restricts n m p n′ m′ p′) (exact-kron (zip n m p n′ m′ p′) e f)

mm-one : Exact (mm 1 1 1) 1
mm-one = exact (λ _ → (λ _ → 1#) ∷ (λ _ → 1#) ∷ (λ _ → 1#) ∷ []) λ where
  (zero , zero , zero , tt) → trans (+-identityʳ _) (*-cong refl (*-cong refl (*-identityʳ _)))

mm-power : ∀ {n r} k → Exact (mm n n n) r → Exact (mm (n ^ k) (n ^ k) (n ^ k)) (r ^ k)
mm-power ℕ.zero    e = mm-one
mm-power {n} (ℕ.suc k) e = mm-kron {n} {n} {n} {n′ = n ^ k} {n ^ k} {n ^ k} e (mm-power {n} k e)
