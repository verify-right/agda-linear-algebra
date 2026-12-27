{-# OPTIONS --safe --without-K #-}

-- Tensors as a presheaf on families of matrices, and tensor powers of one
-- matrix as a special case.
--
-- An arrow es → ds is one matrix for each leg (`Maps es ds`). `presheaf` states
-- that `Tensor.Finite.act` is a contravariant functor of it. A single matrix
-- g : Matrix a b gives the family with g on each of d legs, and this is a
-- functor (`diagonal`). `power g` is the action of g^{⊗d} in the coordinates
-- indexed by words. `power-act` identifies it with `act` on that family, so its
-- laws (`power-presheaf`) follow, for rectangular matrices as well.
-- Reference: S. Mac Lane, Categories for the Working Mathematician, chapter II.
open import Algebra.Bundles using (CommutativeRing)

module Tensor.Presheaf {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; replicate)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Matrix.Determinant.Base R using (box; box-cong; box-scale; term)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Shape.Category using (IsPresheaf; IsFunctorial; restrict)
open import Tensor.Finite commutativeSemiring

presheaf : IsPresheaf {Hom = Maps} {X = Tensor} _≋ᵐ_ (λ {ds} → idMaps ds) _⊙_ _≈ᵗ_ act
presheaf = record
  { isEquivalence = record { refl = λ _ → refl ; sym = λ e i → sym (e i) ; trans = λ e e′ i → trans (e i) (e′ i) }
  ; act-cong = act-cong
  ; act-id   = act-id _
  ; act-⨾    = act-comp
  }

-- The same matrix on each of d legs.
diag : ∀ {a b} d → Matrix a b → Maps (replicate d a) (replicate d b)
diag zero    g = []
diag (suc d) g = g ∷ diag d g

diagonal : ∀ d → IsFunctorial {Hom = Matrix} {Hom′ = Maps} {F₀ = replicate d}
  _≋_ I _·_ _≋ᵐ_ (λ {ds} → idMaps ds) _⊙_ (diag d)
diagonal d = record { F-cong = cong′ d ; F-id = id′ d ; F-⨾ = comp′ d }
  where
  cong′ : ∀ d {a b} {f g : Matrix a b} → f ≋ g → diag d f ≋ᵐ diag d g
  cong′ zero    e = []
  cong′ (suc d) e = e ∷ cong′ d e
  id′ : ∀ d {a} → diag d (I {a}) ≋ᵐ idMaps (replicate d a)
  id′ zero    = []
  id′ (suc d) = (λ _ _ → refl) ∷ id′ d
  comp′ : ∀ d {a b e} (f : Matrix a b) (g : Matrix b e) → diag d (f · g) ≋ᵐ (diag d f ⊙ diag d g)
  comp′ zero    f g = []
  comp′ (suc d) f g = (λ _ _ → refl) ∷ comp′ d f g

-- Words and indices of d equal legs.
index : ∀ {a d} → Vec (Fin a) d → Index (replicate d a)
index []      = tt
index (i ∷ w) = i , index w

word : ∀ {a} d → Index (replicate d a) → Vec (Fin a) d
word zero    _       = []
word (suc d) (i , k) = i ∷ word d k

-- (g^{⊗d} x)(w) = Σ_v x(v) · ∏ᵢ g(wᵢ, vᵢ).
power : ∀ {a b d} → Matrix a b → (Vec (Fin b) d → Carrier) → Vec (Fin a) d → Carrier
power g x w = box (λ v → x v * term (map g w) v)

power-act : ∀ {a b} d (g : Matrix a b) (x : Vec (Fin b) d → Carrier) w →
  power g x w ≈ act (diag d g) (λ k → x (word d k)) (index w)
power-act zero    g x []      = *-identityʳ (x [])
power-act {b = b} (suc d) g x (j ∷ w) = sum-cong-≋ {b} (λ i →
  trans (box-cong {d = d} (λ v → solve 3 (λ x s t → x :* (s :* t) := s :* (x :* t)) refl (x (i ∷ v)) (g j i) (term (map g w) v)))
    (trans (box-scale {d = d} (g j i) _) (*-congˡ (power-act d g (λ v → x (i ∷ v)) w))))

private
  word-index : ∀ {a d} (w : Vec (Fin a) d) → word d (index w) ≡ w
  word-index []      = ≡.refl
  word-index (i ∷ w) = ≡.cong (i ∷_) (word-index w)

  index-word : ∀ {a} d (k : Index (replicate d a)) → index (word d k) ≡ k
  index-word zero    tt      = ≡.refl
  index-word (suc d) (i , k) = ≡.cong (i ,_) (index-word d k)

power-presheaf : ∀ d → IsPresheaf {Hom = Matrix} {X = λ a → Vec (Fin a) d → Carrier}
  _≋_ I _·_ (λ x y → ∀ w → x w ≈ y w) power
power-presheaf d = restrict presheaf (diagonal d) (λ _ _ → refl)
  (record { refl = λ _ → refl ; sym = λ e i → sym (e i) ; trans = λ e e′ i → trans (e i) (e′ i) })
  (λ x k → x (word d k)) (λ e k → e (word d k))
  (λ {_} {x} {y} e w → ≡.subst (λ v → x v ≈ y v) (word-index w) (e (index w)))
  (λ g x k → ≡.subst (λ l → power g x (word d k) ≈ act (diag d g) (λ i → x (word d i)) l) (index-word d k) (power-act d g x (word d k)))
