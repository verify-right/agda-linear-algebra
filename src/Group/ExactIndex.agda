{-# OPTIONS --safe --without-K #-}
-- A group may encode a quotient by its setoid equality. Only the
-- classes need finite representatives, not the underlying carrier.
module Group.ExactIndex where

open import Agda.Primitive using (_⊔_)
open import Algebra.Bundles using (Group)
open import Algebra.Morphism.Bundles using (GroupHomomorphism)
open import Data.Nat.Base using (ℕ; _*_; _≤_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine; injective⇒≤)
open import Data.Product.Base using (∃; _,_; uncurry; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_; refl; cong; cong₂)
import Algebra.Properties.Group
open import Finite.Enum using (enum; module Enumeration)
open import Data.Bool.Base using (true)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (Dec; does; yes; no)

record Order {a ℓ} (G : Group a ℓ) (n : ℕ) : Set (a ⊔ ℓ) where
  constructor order
  open Group G
  field
    rep : Fin n → Carrier
    covers : ∀ x → ∃ λ i → x ≈ rep i
    unique : ∀ i j → rep i ≈ rep j → i ≡ j

module _ {a ℓ} {G : Group a ℓ} where
  open Group G
  private
    bound : ∀ {m n} → Order G m → Order G n → m ≤ n
    bound (order f _ unique) (order g cover _) =
      injective⇒≤ {f = λ i → proj₁ (cover (f i))} λ {i} {j} eq →
        unique i j (trans (proj₂ (cover (f i)))
          (trans (reflexive (cong g eq)) (sym (proj₂ (cover (f j))))))

  order-unique : ∀ {m n} → Order G m → Order G n → m ≡ n
  order-unique x y = N.≤-antisym (bound x y) (bound y x)

-- Only the projection must be a homomorphism. The first map presents
-- its kernel up to setoid equality.
record Extension {a b c α β γ} (A : Group a α) (B : Group b β) (C : Group c γ)
  : Set (a ⊔ b ⊔ c ⊔ α ⊔ β ⊔ γ) where
  private
    module A = Group A
    module B = Group B
    module C = Group C
    module BP = Algebra.Properties.Group B
  field
    ι : A.Carrier → B.Carrier
    π : GroupHomomorphism B.rawGroup C.rawGroup
  private
    module P = GroupHomomorphism π
    f = P.⟦_⟧
  field
    preserve : ∀ {x y} → x A.≈ y → ι x B.≈ ι y
    reflect : ∀ {x y} → ι x B.≈ ι y → x A.≈ y
    zero : ∀ x → f (ι x) C.≈ C.ε
    exact : ∀ y → f y C.≈ C.ε → ∃ λ x → y B.≈ ι x
    onto : ∀ z → ∃ λ y → f y C.≈ z

  product : ∀ {m n} → Order A m → Order C n → Order B (m * n)
  product {m} {n} (order u cu iu) (order v cv iv) = order g cover unique
    where
    lift : Fin n → B.Carrier
    lift j = proj₁ (onto (v j))

    pair : Fin m → Fin n → B.Carrier
    pair i j = ι (u i) B.∙ lift j

    g : Fin (m * n) → B.Carrier
    g k = uncurry pair (remQuot {m} n k)

    cover : ∀ y → ∃ λ k → y B.≈ g k
    cover y = combine i j , B.trans (B.sym (BP.//-rightDividesˡ (lift j) y))
      (B.trans (B.∙-congʳ (B.trans eq (preserve hit)))
        (B.reflexive (cong (uncurry pair) (E.sym (remQuot-combine i j)))))
      where
      j = proj₁ (cv (f y))
      same : f y C.≈ f (lift j)
      same = C.trans (proj₂ (cv (f y))) (C.sym (proj₂ (onto (v j))))
      ker : f (y B.// lift j) C.≈ C.ε
      ker = C.trans (P.homo y (B._⁻¹ (lift j)))
        (C.trans (C.∙-cong same (P.⁻¹-homo (lift j))) (C.inverseʳ _))
      x = proj₁ (exact (y B.// lift j) ker)
      eq = proj₂ (exact (y B.// lift j) ker)
      i = proj₁ (cu x)
      hit = proj₂ (cu x)

    project : ∀ i j → f (pair i j) C.≈ v j
    project i j = C.trans (P.homo (ι (u i)) (lift j))
      (C.trans (C.∙-cong (zero (u i)) (proj₂ (onto (v j)))) (C.identityˡ _))

    inject : ∀ i j s t → pair i j B.≈ pair s t → combine i j ≡ combine s t
    inject i j s t eq with iv j t (C.trans (C.sym (project i j))
      (C.trans (P.⟦⟧-cong eq) (project s t)))
    ... | refl = cong₂ combine (iu i s (reflect (BP.∙-cancelʳ _ _ _ eq))) refl

    unique : ∀ i j → g i B.≈ g j → i ≡ j
    unique i j eq = E.trans (E.sym (combine-remQuot {m} n i))
      (E.trans (uncurry (λ a b → uncurry (inject a b) (remQuot {m} n j))
        (remQuot {m} n i) eq) (combine-remQuot {m} n j))

-- Two extensions with the same intermediate group H.
-- For lattices the groups are K/(K∩I), S/I, B(S)/B(I), T/B(I), T/B(S).
correction : ∀ {a b c d e α β γ δ η} {K : Group a α} {S : Group b β}
  {H : Group c γ} {T : Group d δ} {U : Group e η} {k s h t u} →
  Extension K S H → Extension H T U →
  Order K k → Order S s → Order H h → Order T t → Order U u →
  t * k ≡ u * s
correction {k = k} {s} {h} {t} {u} left right K S H T U =
  E.trans (cong (_* k) (order-unique T (Extension.product right H U)))
    (E.trans (N.*-assoc h u k)
      (E.trans (N.*-comm h (u * k))
        (E.trans (N.*-assoc u k h) (cong (u *_) (order-unique (Extension.product left K H) S)))))

positive : ∀ {a ℓ n} {G : Group a ℓ} → Order G n → Data.Nat.Base.NonZero n
positive {n = Data.Nat.Base.suc n} _ = _
positive {n = Data.Nat.Base.zero} {G} o with proj₁ (Order.covers o (Group.ε G))
... | ()

-- Enumerate the kernel by filtering representatives of B. Two elements
-- of C agree exactly when their covering indices agree.
module _ {a b c α β γ} {A : Group a α} {B : Group b β} {C : Group c γ}
  (seq : Extension A B C) where
  private
    module A = Group A
    module B = Group B
    module C = Group C
    open Extension seq using (ι; π; zero; exact; reflect)
    module P = GroupHomomorphism π
    f = P.⟦_⟧

  kernel-order : ∀ {m n} → Order B m → Order C n → ∃ λ k → Order A k
  kernel-order {m} {n} (order u cu iu) (order v cv iv) = E′.n , order rep cover unique
    where
    label : C.Carrier → Fin n
    label x = proj₁ (cv x)

    is-zero : ∀ x → label x ≡ label C.ε → x C.≈ C.ε
    is-zero x e = C.trans (proj₂ (cv x))
      (C.trans (C.reflexive (cong v e)) (C.sym (proj₂ (cv C.ε))))

    test : ∀ x → x C.≈ C.ε → label x ≡ label C.ε
    test x e = iv _ _ (C.trans (C.sym (proj₂ (cv x))) (C.trans e (proj₂ (cv C.ε))))

    pick : ∀ i → Dec (label (f (u i)) ≡ label C.ε)
    pick i = label (f (u i)) ≟ label C.ε
    module E′ = Enumeration (enum (λ i → does (pick i)))

    extract : ∀ i → ∃ λ x → u (E′.elt i) B.≈ ι x
    extract i = exact _ (is-zero _ (truth (E′.elt i) (E′.in-S i)))
      where
      truth : ∀ j → does (pick j) ≡ true → label (f (u j)) ≡ label C.ε
      truth j with pick j
      ... | yes e = λ _ → e
      ... | no _ = λ ()

    rep : Fin E′.n → A.Carrier
    rep i = proj₁ (extract i)

    cover : ∀ x → ∃ λ i → x A.≈ rep i
    cover x = let j , e = cu (ι x)
                  i , eq = E′.index j (accept j e)
              in i , reflect (B.trans e (B.trans (B.reflexive (cong u (E.sym eq))) (proj₂ (extract i))))
      where
      accept : ∀ j → ι x B.≈ u j → does (pick j) ≡ true
      accept j e with pick j
      ... | yes _ = refl
      ... | no bad = ⊥-elim (bad (test _ (C.trans (C.sym (P.⟦⟧-cong e)) (zero x))))
        where open import Data.Empty using (⊥-elim)

    unique : ∀ i j → rep i A.≈ rep j → i ≡ j
    unique i j e = E′.inj (iu _ _ (B.trans (proj₂ (extract i))
      (B.trans (Extension.preserve seq e) (B.sym (proj₂ (extract j))))))
