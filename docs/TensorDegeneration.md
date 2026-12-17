# Extracting tensor decompositions from polynomials

An exact decomposition writes a tensor as a sum of products. For three
legs its entries have the form

    T(i,j,k) = Σₛ aₛ(i) bₛ(j) cₛ(k).

[Exact](../src/Tensor/Decomposition.agda) stores the factors and a proof
of that identity at every index. [Approx](../src/Tensor/Degeneration.agda)
allows polynomial factors. In an `Approx T h r` certificate the sum has
r terms, every coefficient below h vanishes and coefficient h equals T.
The cancellation happens in the sum. Individual terms may have smaller
degrees, and some entries of T may vanish.

## Extract the coefficient

For h = 2 and three legs the possible degrees of a product contributing
to the answer are

    (0,0,2) (0,1,1) (0,2,0) (1,0,1) (1,1,0) (2,0,0).

For example, (0,1,1) contributes the constant vector of a, the linear
vector of b and the linear vector of c. These form one exact pure tensor.
No evaluation points or division are required.

[extract](../src/Tensor/Extraction.agda) constructs those terms recursively.
If the first leg contributes degree zero, take its constant vector and
continue with one fewer leg. Otherwise drop its constant coefficient and
reduce the requested degree by one. With one leg, read the requested
coefficient directly. At degree zero take the constant vector on every
leg. This gives Pascal's recurrence for the number of terms per input
summand. For n ≥ 1 legs the total is r times C(h+n−1,n−1), including
any zero terms. With no legs the product is the empty product and this
counting argument does not apply.

## Compose certificates

* `restrict` acts on each polynomial vector with the given matrix of
  constant coefficients. The direction of `Restricts T U` is from T to U.
* `plus-same` concatenates lists of summands for pointwise addition at
  the same degree. `block` first embeds both tensors into disjoint
  coordinate blocks on every leg. For unequal degrees `block-max`
  multiplies one leg by X as often as needed. This requires a leg.
* [product](../src/Tensor/Amplification.agda) pairs corresponding legs.
  It adds degrees and multiplies term counts. A `Zip` witness checks
  the number of legs and the output dimensions. For three legs the
  witness is `leg (leg (leg end))`.
* `amplify` gives degree kh and rᵏ terms for the kth Kronecker power.
  The number of legs stays fixed, so `exact-power` uses at most
  rᵏ(1+kh)ⁿ⁻¹ terms. The zeroth power has one coordinate on every leg.

The coefficient interface takes two commutative semirings and the laws
in [Tensor.Coefficients](../src/Tensor/Coefficients.agda). They describe
the operations used by the proof. In particular, they do not impose a
global degree bound on the representation. A polynomial implementation
can use finite lists with trailing zeros identified.

## Schönhage's example

Take an a by b outer product and an independent scalar product indexed
by the (a−1)(b−1) interior grid cells, with a,b positive. The scalar
output is coordinate zero. The remaining outputs are the ab grid cells
in row-major order. Each grid cell supplies one product. At an interior
cell (i,j) multiply

    (xᵢ + X uᵢⱼ)(yⱼ + X vᵢⱼ).

The first row receives the negative column sums of the u perturbations
and the first column receives the negative row sums of the v perturbations.
For each grid output take X² times its own product. For the scalar output
sum all products and subtract (Σᵢ xᵢ)(Σⱼ yⱼ) using one extra product.
The constant and linear terms cancel there. Only the interior products
contribute to degree two. [simultaneous](../src/Tensor/Schonhage.agda)
therefore gives ab+1 terms over a commutative polynomial ring.
For a = 2, b = 3 this is seven terms. Extraction gives 42 exact terms.
These are upper bounds from the supplied certificates.

## Sources

The coordinate conventions follow [TauCeti, HasDecomposition and restrictLE](https://github.com/TauCetiProject/TauCeti/blob/46e44f3143644397ef96b927d7746cb4b7bf559b/TauCeti/LinearAlgebra/CoordTensor/Basic.lean#L224).
The recursive extraction is a constructive counterpart of
[HasBorderDecomposition.hasDecomposition_multichoose_mul](https://github.com/TauCetiProject/TauCeti/blob/46e44f3143644397ef96b927d7746cb4b7bf559b/TauCeti/LinearAlgebra/CoordTensor/BorderRank.lean#L356).
The grid follows [hasBorderDecomposition_mmRect_add_mmRect](https://github.com/TauCetiProject/TauCeti/blob/46e44f3143644397ef96b927d7746cb4b7bf559b/TauCeti/LinearAlgebra/CoordTensor/Schonhage.lean#L341)
and M. Bläser, [Fast Matrix Multiplication, Lemma 7.1](https://theoryofcomputing.org/articles/gs005/).
