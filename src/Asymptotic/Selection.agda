{-# OPTIONS --safe --without-K #-}
module Asymptotic.Selection where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _⊔_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n≤n; m/n*n≤m)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym; trans; cong)
open import Relation.Nullary using (yes; no)
open import Asymptotic.Rate using (Small; half)

record Schedule {p} (B : ℕ → ℕ → Set p) : Set p where
  constructor schedule
  field
    cost : ℕ → ℕ
    modulus : Small cost
    run : ∀ n → B n (cost n)

Good : ∀ {p} → (ℕ → ℕ → Set p) → Set p
Good B = ∀ q → ∃ λ n → ∃ λ b → 1 ≤ n × q * b ≤ n × B n b

private
  module Search {p} {A : Set p} (price : A → ℕ) (f : ℕ → A) where
    best : ∀ n → ∃ λ a → ∀ i → i ≤ n → price a ≤ price (f i)
    best zero = f 0 , λ { zero _ → ≤-refl }
    best (suc n) with best n
    ... | a , e with price a ≤? price (f (suc n))
    ...   | yes h = a , λ i le → split i le
      where
      split : ∀ i → i ≤ suc n → price a ≤ price (f i)
      split i le with i ≤? n
      ... | yes p = e i p
      ... | no p rewrite ≤-antisym le (≰⇒> p) = h
    ...   | no h = f (suc n) , split
      where
      split : ∀ i → i ≤ suc n → price (f (suc n)) ≤ price (f i)
      split i le with i ≤? n
      ... | yes p = ≤-trans (≰⇒≥ h) (e i p)
      ... | no p rewrite ≤-antisym le (≰⇒> p) = ≤-refl

module Select {p} (B : ℕ → ℕ → Set p)
  (empty : B 0 0)
  (join : ∀ {n m b c} → B n b → B m c → B (n + m) (b + c))
  {a} (unit : B 1 a) (blocks : Good B) where

  private
    repeat : ∀ {n b} → B n b → ∀ k → B (k * n) (k * b)
    repeat x zero = empty
    repeat x (suc k) = join x (repeat x k)

    leftover : ∀ t → B t (t * a)
    leftover t = subst (λ n → B n (t * a)) (*-identityʳ t) (repeat unit t)

    pack : ∀ n {d b} → 1 ≤ d → B d b → ∃ λ c → B n c
    pack n {suc d} {b} pos x = (n % D) * a + (n / D) * b ,
      subst (λ i → B i ((n % D) * a + (n / D) * b)) (sym (m≡m%n+[m/n]*n n D))
        (join (leftover (n % D)) (repeat x (n / D)))
      where D = suc d

    option : ∀ n (q : ℕ) → ∃ λ c → B n c
    option n zero = n * a , leftover n
    option n (suc q) = let d , b , pos , rate , x = blocks q in pack n pos x

    winner : ∀ n → ∃ λ c → B n c
    winner n = proj₁ (Search.best proj₁ (option n) n)

    bound : ∀ n q → q ≤ n → proj₁ (winner n) ≤ proj₁ (option n q)
    bound n = proj₂ (Search.best proj₁ (option n) n)

    estimate : ∀ q n {d b} (pos : 1 ≤ d) (x : B d b) → (q + q) * b ≤ d →
      (q + q) * (d * a) ≤ n → q * proj₁ (pack n pos x) ≤ n
    estimate q n {suc d} {b} pos x rate h = half {q} {(n % D) * a} {(n / D) * b}
      (≤-trans (*-monoʳ-≤ (q + q) (*-monoˡ-≤ a (m%n≤n n D))) h)
      (≤-trans (≤-reflexive (flip (q + q) (n / D) b))
        (≤-trans (*-monoʳ-≤ (n / D) rate) (m/n*n≤m n D)))
      where
      D = suc d
      flip : ∀ i j k → i * (j * k) ≡ j * (i * k)
      flip i j k = trans (sym (*-assoc i j k)) (trans (cong (_* k) (*-comm i j)) (*-assoc j i k))

  small : Small (λ n → proj₁ (winner n))
  small q =
    let d , b , pos , rate , x = blocks (q + q)
        i = suc (q + q)
        j = (q + q) * (d * a)
    in i ⊔ j , λ n h →
      ≤-trans (*-monoʳ-≤ q (bound n i (≤-trans (m≤m⊔n i j) h)))
        (estimate q n pos x rate (≤-trans (m≤n⊔m i j) h))

  select : Schedule B
  select = schedule _ small (λ n → proj₂ (winner n))
