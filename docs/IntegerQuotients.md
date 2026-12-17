# Integer images and finite quotients

Suppose the columns of A generate a lattice and y is an integer vector.
To decide whether y belongs to its saturation, solve

    A x = d y

for a positive integer d. For example, take A with rows (2,1) and (0,2)
and y = (0,1). The first equation forces the second coordinate of x to be
even. The second equation then forces d to be divisible by 4. Taking
x = (−1,2) works for d = 4.

## Compute all possible multipliers

Project the integer kernel of [y | −A] onto its first coordinate.
This projection is an ideal. A Bézout combination of the projected
generators gives its nonnegative generator and a corresponding lift.
Every other multiplier is divisible by that generator.

Use [compute-period](../src/Integer/ImageMembership.agda) and inspect
`Period.order`. A value of 0 means no positive multiplier works.
A value of 1 means y already belongs to the image. For a finite family
of columns, [bounded?](../src/Integer/BatchMembership.agda) gives one
positive multiplier and a matrix of lifts. Its multiplier need not be
minimal.

This specializes the membership criterion in
[TauCeti, mem_saturation_iff](https://github.com/TauCetiProject/TauCeti/blob/46e44f3143644397ef96b927d7746cb4b7bf559b/TauCeti/Algebra/Module/Submodule/Saturation.lean#L87).

## Work in generator coordinates

For a second matrix B, [Relative A B](../src/Integer/RelativeSmith.agda)
computes a matrix P whose image consists of all y with By in the image
of A. Thus two coordinate vectors represent the same class modulo P
exactly when their images under B agree modulo A. The kernel of B is
automatically included. For example, B = [2 4] and A = [6] give the
three classes of 0, 2 and 4 modulo 6.

Use `full?` to decide if every coordinate vector has a positive
multiple in the image of P. When this holds, the Smith diagonal
gives a finite product of cyclic groups. Each nonzero diagonal entry
d contributes residues 0 through d − 1. Without fullness a missing
pivot can contribute a free coordinate.

## Compare certificates

[Divisors](../src/Integer/SmithDivisors.agda) characterizes the product
of the first k pivots by divisibility in both directions against the
k-row, k-column minors. For k = 0 the product is 1. Above the rank it
is 0. Cancel successive positive prefixes to recover each nonzero
pivot. [invariant](../src/Integer/SmithUnique.agda) therefore gives
entrywise equality of Smith matrices for equivalent inputs.
This is the integer counterpart of
[CoqEAL, Smith_gcdr_spec and Smith_unicity](https://github.com/rocq-community/coqeal/blob/b08a6cd44d73191a2fc58449e50d2c897b7f7146/theory/smith_complements.v#L304).
