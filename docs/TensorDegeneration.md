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

## From efficient powers to a schedule

Suppose a certificate at length n costs b extra bits, so its multiplicative
overhead is 2ᵇ. In [Selection](../src/Asymptotic/Selection.agda), certificates
can be concatenated by adding lengths and costs. Supply an empty certificate,
a length-one certificate of cost a and, for each q, a block of positive
length D and cost b with qb ≤ D.

Write n = sD + t with t < D. Repeating the block and filling the remainder
costs sb + ta. At length n the selector compares the all-unit plan with
the plans at precisions 0 through n−1. It keeps both the cheapest cost and
its witness. For example, when a nonempty batch costs one setup charge,
[Example](../src/Asymptotic/Example.agda) computes cost one at length four.

For precision q use the block at 2q. Once n ≥ max(2q+1, 2qDa), this block
is among the candidates and 2qsb ≤ sD ≤ n and 2qta ≤ 2qDa ≤ n.
Hence q times the selected cost is at most n. This explicit threshold
uses only finite comparisons of natural numbers.

For a compatible semiring comparison, take the certificate to be
xⁿ ≼ 2ᵇ · yⁿ. A schedule for every length with the above kind of modulus
witnesses x ≲ y. Composition and multiplication add costs. To add a common
summand, bound the costs at all exponents up to n by their maximum.
The maximum remains sublinear because the finitely many early costs
eventually fit the bound. See [Preorder](../src/Asymptotic/Preorder.agda).

[Flatten](../src/Asymptotic/Flatten.agda) also handles a schedule whose
comparisons are themselves schedules. At precision 2q choose an outer
block of length D and cost b. Run its inner schedule at a positive M
past its threshold for 2q. This gives length DM and cost Mb + g(M),
where g is the inner cost. Each term uses at most half the allowed budget
for positive q. The length-one witnesses supply the filler. This proves
idempotence without a uniform bound on the inner thresholds.

## Which cancellation laws compute?

[Strassen](../src/Asymptotic/Strassen.agda) assumes natural casts reflect
order and every b with ¬(b ≼ 0) dominates any a after taking sufficiently
many copies. Domination includes the count and comparison. These properties
pass to schedules. The comparison x ≲ 0 already gives x ≼ 0 at length one.

* From xz ≲ yz and ¬(z ≼ 0), obtain x ≲ y.
* From x+z ≲ y+z, obtain ¬¬(x ≲ y). A decision for x ≼ 0 suffices to
  obtain a schedule. If x ≼ 0, compose with 0 ≼ y. Otherwise y ≼ 0
  contradicts the double negation by transitivity and zero reflection.
  A nonzero y absorbs the overhead by domination.
* A decision for y ≼ 0 together with stability of x ≼ 0 also suffices.
  Stability means that double negation implies the comparison.

[Zero](../src/Tensor/Zero.agda) and
[DegenerationZero](../src/Tensor/DegenerationZero.agda) treat fixed shapes.
A local linear map sends zero to zero, including over polynomial coefficients.
Conversely identity maps witness any pointwise zero target at any requested
leading degree. Thus a scalar zero test suffices and a single coordinate
recovers the scalar problem. This addresses the zero comparison only.
A tensor application must separately establish the semiring and Strassen
laws, with the smaller tensor on the receiving end of restriction.

These are constructive counterparts of TauCeti's
[asympLE_asympLE](https://github.com/TauCetiProject/TauCeti/blob/46e44f3143644397ef96b927d7746cb4b7bf559b/TauCeti/Algebra/Order/AsymptoticSpectrum/AsymptoticPreorder.lean#L241)
and [asympLE_cancel](https://github.com/TauCetiProject/TauCeti/blob/46e44f3143644397ef96b927d7746cb4b7bf559b/TauCeti/Algebra/Order/AsymptoticSpectrum/Cancellation.lean#L230).

### Why the general additive law needs a logical hypothesis

[Logic](../src/Asymptotic/Logic.agda) compares two principles at the
lowest universe. Universal additive cancellation for witnessed asymptotic
Strassen comparisons is equivalent to double-negation elimination for
small types. The forward implication uses the following family of orders.

Fix a type P with ¬¬P. Take intervals [l,u] of natural numbers with l ≤ u
and componentwise addition and multiplication. Compare a to b when

1. the lower endpoint of a is at most that of b, and
2. if b has upper endpoint zero and a has nonzero upper endpoint, we can
   produce an element of P.

The second condition composes by testing the intermediate upper endpoint.
It survives addition and multiplication by the zero laws for natural sums
and products. Natural casts are [n,n], so lower endpoints reflect order.
If b fails to compare to zero, its lower endpoint is positive. Otherwise
any element of P would give that comparison, contradicting ¬¬P. Thus
l(a)+1 copies of b dominate a.

Now [0,1]+1 compares to 0+1. Lift this comparison, cancel 1 and reflect
the result at exponent one. Comparing [0,1] to zero produces P.
Conversely double-negation elimination applied to the weak cancellation
theorem returns a schedule. These implications concern a uniform law
over all such orders. They place no restriction on a single instance
with a computable zero test.
