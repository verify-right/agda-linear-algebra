{-# OPTIONS --safe --without-K #-}
-- Shapes and dependent indices of finite tensors; independent of the coefficients.
module Tensor.Index where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_)
open import Data.Unit.Base using (⊤)

Shape : Set
Shape = List ℕ

Index : Shape → Set
Index []       = ⊤
Index (d ∷ ds) = Fin d × Index ds
