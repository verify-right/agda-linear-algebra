{-# OPTIONS --safe --without-K #-}
-- Congruence modulo an element g of a commutative ring: x ≡ y mod g when x = y + g·z for some z.
-- It is an equivalence relation compatible with + and multiplication (`≈⇒Mod`, `Mod-sym`, `Mod-trans`, `Mod-+`,
-- `Mod-*`), and it depends on g only up to a unit (`unit-factor`, `unit-unfactor`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. II §1 (ideals and congruences).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.ModuloElement {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Integer.Base using (+_)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.Core using (Rel)
open CommutativeRing R
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Relation.Binary.Reasoning.Setoid setoid

Mod : Carrier → Rel Carrier _
Mod g x y = ∃ λ z → x ≈ y + g * z

module _ {g : Carrier} where
  ≈⇒Mod : ∀ {x y} → x ≈ y → Mod g x y
  ≈⇒Mod {x} {y} e = 0# , trans e (solve 2 (λ y g → y := y :+ g :* con (+ 0)) refl y g)

  Mod-sym : ∀ {x y} → Mod g x y → Mod g y x
  Mod-sym {x} {y} (z , e) = - z , (begin
    y                    ≈⟨ solve 3 (λ y g z → y := (y :+ g :* z) :+ g :* (:- z)) refl y g z ⟩
    (y + g * z) + g * - z ≈⟨ +-cong (sym e) refl ⟩
    x + g * - z          ∎)

  Mod-trans : ∀ {x y w} → Mod g x y → Mod g y w → Mod g x w
  Mod-trans {x} {y} {w} (z , e) (z′ , e′) = z′ + z , (begin
    x                      ≈⟨ e ⟩
    y + g * z              ≈⟨ +-cong e′ refl ⟩
    (w + g * z′) + g * z   ≈⟨ solve 4 (λ w g z z′ → (w :+ g :* z′) :+ g :* z := w :+ g :* (z′ :+ z)) refl w g z z′ ⟩
    w + g * (z′ + z)       ∎)

  Mod-+ : ∀ {x y x′ y′} → Mod g x y → Mod g x′ y′ → Mod g (x + x′) (y + y′)
  Mod-+ {x} {y} {x′} {y′} (z , e) (z′ , e′) = z + z′ , (begin
    x + x′                          ≈⟨ +-cong e e′ ⟩
    (y + g * z) + (y′ + g * z′)     ≈⟨ solve 5 (λ y y′ g z z′ → (y :+ g :* z) :+ (y′ :+ g :* z′) := (y :+ y′) :+ g :* (z :+ z′)) refl y y′ g z z′ ⟩
    (y + y′) + g * (z + z′)         ∎)

  Mod-* : ∀ a {x y} → Mod g x y → Mod g (a * x) (a * y)
  Mod-* a {x} {y} (z , e) = a * z , (begin
    a * x              ≈⟨ *-cong refl e ⟩
    a * (y + g * z)    ≈⟨ solve 4 (λ a y g z → a :* (y :+ g :* z) := a :* y :+ g :* (a :* z)) refl a y g z ⟩
    a * y + g * (a * z) ∎)

-- Congruence modulo g and modulo g·u agree when u is a unit.
unit-factor : ∀ {g u v x y} → u * v ≈ 1# → Mod g x y → Mod (g * u) x y
unit-factor {g} {u} {v} {x} {y} uv (z , e) = v * z , (begin
  x                  ≈⟨ e ⟩
  y + g * z          ≈⟨ +-cong refl (*-cong refl (trans (sym (*-identityˡ z)) (*-cong (sym uv) refl))) ⟩
  y + g * ((u * v) * z) ≈⟨ solve 5 (λ y g u v z → y :+ g :* ((u :* v) :* z) := y :+ (g :* u) :* (v :* z)) refl y g u v z ⟩
  y + (g * u) * (v * z) ∎)

unit-unfactor : ∀ {g u x y} → Mod (g * u) x y → Mod g x y
unit-unfactor {g} {u} {x} {y} (z , e) = u * z , trans e (+-cong refl (*-assoc g u z))

