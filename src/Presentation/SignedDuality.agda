{-# OPTIONS --safe --without-K #-}
-- Signed annihilator duality for kernel-presented linear relations over a finite field.
--
-- A relation R ⊆ Fᵃ × Fᵇ is presented by  R(x,y) :⇔ A x + B y = 0.  Its signed dual is
--     D(R) = {(u,v) | ∀ (x,y) ∈ R. x·u = y·v}.
-- The dual is the image of a linear map: (u,v) ∈ D(R) ⇔ ∃ λ. u = Aᵀλ ∧ −v = Bᵀλ.
--   (`dual-sound`, `dual-complete`).
-- Soundness is the identity λ·(A x) + λ·(B y) = 0. Completeness is the Fredholm alternative
-- (`LinearAlgebra.Factorization.alternative`) for the stacked matrix [A | B] and the vector (u, −v):
-- either it is a combination of rows, or some (x,y) ∈ R separates it, which contradicts (u,v) ∈ D(R).
open import Algebra.Structures using (IsCommutativeRing)
open import Fin.Elimination using (+-elim)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.SignedDuality {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Fin.Base as Fin using (_↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; Kernel; _≐_; module Solve)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym; Id; dot-row; _ᵀ)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-neg) public
open import LinearAlgebra.Factorization isField _≟_ inverse using (alternative; comb)
open import Presentation.Join isField inverse nontrivial using (dot-cat; dot-add-vec)
open import Matrix.Concat using (hcat)
open import Data.Vec.Functional using (_++_)
open import Data.Vec.Functional.Properties using (lookup-++ˡ; lookup-++ʳ)
import Presentation.Image isField inverse nontrivial as Image
import Presentation.Join isField inverse nontrivial as J
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
open CommutativeRing Field using (_*_; 0#; -_; -‿inverseˡ; -‿inverseʳ; +-assoc; +-identityˡ; +-identityʳ; +-comm; zeroʳ)
  renaming (_+_ to _⊞_)

-- Elementary identities, reused by `Presentation.SignedComposition`.
eq-neg : ∀ u w → u ⊞ w ≡ 0# → u ≡ - w
eq-neg u w e = trans (sym (+-identityʳ u)) (trans (cong (u ⊞_) (sym (-‿inverseʳ w)))
  (trans (sym (+-assoc u w (- w))) (trans (cong (_⊞ - w) e) (+-identityˡ (- w)))))

neg-neg : ∀ w → - (- w) ≡ w
neg-neg w = sym (eq-neg w (- w) (-‿inverseʳ w))

module _ {m a b : ℕ} (A : Matrix m a) (B : Matrix m b) where

  -- The relation presented by A x + B y = 0.
  Rel : Row a → Row b → Set
  Rel x y = ∀ i → dot (A i) x ⊞ dot (B i) y ≡ 0#

  -- The signed dual, stated semantically.
  Dual : Row a → Row b → Set
  Dual u v = ∀ x y → Rel x y → dot x u ≡ dot y v

  -- The dual presented as an image.
  DualWitness : Row a → Row b → Set
  DualWitness u v = Σ (Row m) λ l → (u ≐ comb l A) × (comb l B ≐ λ j → - v j)

  private
    rowsum : ∀ (l : Row m) x y → Rel x y → dot l (λ i → dot (A i) x) ⊞ dot l (λ i → dot (B i) y) ≡ 0#
    rowsum l x y r = trans (sym (dot-add-vec l _ _)) (trans (dot-cong l r) (Image.dot-zeroVec l))

  dual-sound : ∀ u v → DualWitness u v → Dual u v
  dual-sound u v (l , ue , ve) x y r = trans (trans (dot-cong x ue) (trans (dot-sym x _) (sym (dot-dot l A x)))) (trans (eq-neg _ _ (rowsum l x y r)) qq)
    where
    qq : - dot l (λ i → dot (B i) y) ≡ dot y v
    qq = trans (cong -_ (trans (dot-dot l B y) (trans (trans (dot-sym _ y) refl) (trans (dot-cong y ve) (dot-neg y v))))) (trans (cong -_ (cong -_ refl)) (neg-neg (dot y v)))

  private
    M : Matrix m (a ℕ.+ b)
    M = hcat A B

    g : Row a → Row b → Row (a ℕ.+ b)
    g u v = u ++ (λ j → - v j)

    -- Entries of a row combination of the stacked matrix.
    comb-left : ∀ (l : Row m) j → comb l M (j ↑ˡ b) ≡ comb l A j
    comb-left l j = dot-cong l (λ i → cong [ A i , B i ] (splitAt-↑ˡ a j b))

    comb-right : ∀ (l : Row m) j → comb l M (a ↑ʳ j) ≡ comb l B j
    comb-right l j = dot-cong l (λ i → cong [ A i , B i ] (splitAt-↑ʳ a b j))

    g-left : ∀ u v j → g u v (j ↑ˡ b) ≡ u j
    g-left u v j = lookup-++ˡ u (λ k → - v k) j

    g-right : ∀ u v j → g u v (a ↑ʳ j) ≡ - v j
    g-right u v j = lookup-++ʳ u (λ k → - v k) j

  dual-complete : ∀ u v → Dual u v → DualWitness u v
  dual-complete u v d with alternative M (g u v)
  ... | inj₁ (l , eq) = l , (λ j → trans (sym (g-left u v j)) (trans (eq _) (comb-left l j)))
                          , (λ j → trans (sym (comb-right l j)) (trans (sym (eq _)) (g-right u v j)))
  ... | inj₂ (w , kw , sep) = ⊥-elim (sep zero-pairing)
    where
    x : Row a
    x j = w (j ↑ˡ b)
    y : Row b
    y j = w (a ↑ʳ j)
    r : Rel x y
    r i = trans (sym (dot-cat A B i w)) (kw i)
    -- g·w = x·u + y·(−v) = x·u − y·v = 0
    zero-pairing : dot (g u v) w ≡ 0#
    zero-pairing = trans (J.sum-split a (λ j → g u v j * w j))
      (trans (cong₂ _⊞_ (sum-cong-≋ (λ j → cong (_* w (j ↑ˡ b)) (g-left u v j)))
                        (sum-cong-≋ (λ j → cong (_* w (a ↑ʳ j)) (g-right u v j))))
        (trans (cong₂ _⊞_ (dot-sym u x) (dot-sym (λ j → - v j) y))
          (trans (cong₂ _⊞_ (d x y r) (dot-neg y v))
            (-‿inverseʳ (dot y v)))))

  -- Double dual: D(D(R)) = R.  The unit witnesses λ = eᵢ give back the equations of R.
  DualDual : Row a → Row b → Set
  DualDual x y = ∀ u v → Dual u v → dot u x ≡ dot v y

  rel⇒dual² : ∀ x y → Rel x y → DualDual x y
  rel⇒dual² x y r u v d = trans (dot-sym u x) (trans (d x y r) (dot-sym y v))

  dual²⇒rel : ∀ x y → DualDual x y → Rel x y
  dual²⇒rel x y dd i = trans (cong (_⊞ dot (B i) y) step) (-‿inverseˡ (dot (B i) y))
    where
    witness : DualWitness (A i) (λ j → - B i j)
    witness = Id m i , (λ j → sym (dot-row i (λ i′ → A i′ j)))
                     , (λ j → trans (dot-row i (λ i′ → B i′ j)) (sym (neg-neg (B i j))))
    step : dot (A i) x ≡ - dot (B i) y
    step = trans (dd (A i) (λ j → - B i j) (dual-sound _ _ witness))
             (trans (dot-sym (λ j → - B i j) y) (trans (dot-neg y (B i)) (cong -_ (dot-sym y (B i)))))

-- D(id) = id: the dual of the identity relation x = y is the identity relation u = v.
module _ {a : ℕ} where
  dual-id⇒eq : ∀ (u v : Row a) → (∀ x y → x ≐ y → dot x u ≡ dot y v) → u ≐ v
  dual-id⇒eq u v d l = trans (sym (dot-row l u)) (trans (d (Id a l) (Id a l) (λ _ → refl)) (dot-row l v))

  eq⇒dual-id : ∀ (u v : Row a) → u ≐ v → ∀ x y → x ≐ y → dot x u ≡ dot y v
  eq⇒dual-id u v e x y xy = trans (dot-cong x e) (trans (dot-sym x v) (trans (dot-cong v xy) (dot-sym v y)))

------------------------------------------------------------------------
-- Kernel presentation of the dual.
-- The dual is the image of Mᵀ, M = [A | B], at the vector g(u,v) = (u, −v). By image–kernel duality
-- (`Presentation.Image`) it is also a kernel: (u,v) ∈ D(R) ⇔ Nᵀ·g(u,v) = 0, where N are the kernel generators of M.
-- So D(R) is again kernel-presented, by the stacked annihilator `dualMatrix`, of nullity rank M.
split-fin : ∀ {a b} (P : Fin (a ℕ.+ b) → Set) → (∀ j → P (j ↑ˡ b)) → (∀ j → P (a ↑ʳ j)) → ∀ i → P i
split-fin {a} = +-elim a

module _ {m a b : ℕ} (A : Matrix m a) (B : Matrix m b) where
  private
    M : Matrix m (a ℕ.+ b)
    M = hcat A B

    g : Row a → Row b → Row (a ℕ.+ b)
    g u v = u ++ (λ j → - v j)

    MT : Matrix (a ℕ.+ b) m
    MT i l = M l i

    comb-sym : ∀ (l : Row m) i → dot (MT i) l ≡ comb l M i
    comb-sym l i = dot-sym (MT i) l

    comb-left : ∀ (l : Row m) j → comb l M (j ↑ˡ b) ≡ comb l A j
    comb-left l j = dot-cong l (λ i → cong [ A i , B i ] (splitAt-↑ˡ a j b))

    comb-right : ∀ (l : Row m) j → comb l M (a ↑ʳ j) ≡ comb l B j
    comb-right l j = dot-cong l (λ i → cong [ A i , B i ] (splitAt-↑ʳ a b j))

    g-left : ∀ u v j → g u v (j ↑ˡ b) ≡ u j
    g-left u v j = lookup-++ˡ u (λ k → - v k) j

    g-right : ∀ u v j → g u v (a ↑ʳ j) ≡ - v j
    g-right u v j = lookup-++ʳ u (λ k → - v k) j

  -- The matrix presenting D(R) as a kernel.
  dualMatrix : Matrix (Solve.nullity (MT ᵀ)) (a ℕ.+ b)
  dualMatrix = Image.annihilator MT

  dual⇒kernel : ∀ u v → Dual A B u v → Kernel dualMatrix (g u v)
  dual⇒kernel u v d with dual-complete A B u v d
  ... | l , ue , ve = Image.colspace⇒annihilated MT (g u v) (l , row-eq)
    where
    row-eq : ∀ i → dot (MT i) l ≡ g u v i
    row-eq = split-fin (λ i → dot (MT i) l ≡ g u v i)
      (λ j → trans (comb-sym l (j ↑ˡ b)) (trans (comb-left l j) (trans (sym (ue j)) (sym (g-left u v j)))))
      (λ j → trans (comb-sym l (a ↑ʳ j)) (trans (comb-right l j) (trans (ve j) (sym (g-right u v j)))))

  kernel⇒dual : ∀ u v → Kernel dualMatrix (g u v) → Dual A B u v
  kernel⇒dual u v k with Image.annihilated⇒colspace MT (g u v) k
  ... | l , row-eq = dual-sound A B u v (l , (λ j → trans (sym (g-left u v j)) (trans (sym (row-eq (j ↑ˡ b))) (trans (comb-sym l (j ↑ˡ b)) (comb-left l j)))) ,
                                              (λ j → trans (sym (comb-right l j)) (trans (sym (comb-sym l (a ↑ʳ j))) (trans (row-eq (a ↑ʳ j)) (g-right u v j)))))
