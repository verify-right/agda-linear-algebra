# QLA 15 handoff

## Initial audit status

At the initial audit, no source or public documentation changes had been made. P0.1 had not started: the checkout has cyclic trace, fixed-field, orbit-basis, affine-solving and finite-field transport modules, but no interface connecting the fixed-field basis constructed by `OrbitBasis` to a presented base field `𝔽_q` on `Fin q`. This report captures that audit and proof route. P0.2 and P1 were not started.

## Inspected results

- `LinearAlgebra.CyclicTrace.tr` defines the additive cyclic trace and proves `trace-fixed` by telescoping, without division by the period.
- `LinearAlgebra.FiniteTrace` finds witnesses for exact order by finite search.
- `LinearAlgebra.OrbitBasis.Periodic.ExactOrder` constructs a fixed-scalar basis and trace-dual reconstruction under an exact-period and exact-order hypothesis.
- `LinearAlgebra.FixedField` packages fixed elements as a commutative ring; its carrier is a dependent pair over the ambient field.
- `LinearAlgebra.Elimination.Solve` supplies constructive kernel coordinates and rank-nullity for matrices over a discrete field. `LinearAlgebra.AffineSolve` decides affine systems and parametrizes their fibres. `FiniteFieldTransport` counts such fibres after a field has been enumerated as `Fin q`.
- The adjacent `agda-tensor-geometry` checkout contains `Algebra.FrobeniusDescentExact`, which reuses `OrbitBasis` for semilinear vector descent. It is not an Artin–Schreier exactness proof, is not a dependency of this checkout, and must not be added as one.

## Exact missing results and proof route

The requested exact sequence needs the following bridge before the existing matrix and affine-solve results apply:

1. A constructive enumeration or coordinate equivalence of the fixed field of `x ↦ x^q` with the supplied base field `𝔽_q`, compatible with its field operations.
2. A proof that the trace polynomial `X + X^q + ⋯ + X^{q^{d−1}}` is nonzero and has degree below `q^d`, so the polynomial root bound gives an element of nonzero trace. This proves trace surjectivity without assuming `Tr(1) ≠ 0`.
3. A coordinate representation of `σ − id` and trace as `𝔽_q`-linear maps. Rank-nullity then gives `im(σ − id) = ker(Tr)` from `ker(σ − id) = 𝔽_q` and trace surjectivity. `AffineSolve` constructs a preimage; its fibre theorem gives the translate of the kernel and the fibre count `q`.

The available `OrbitBasis` proof gives a basis over its fixed-scalar carrier, but does not identify that carrier with the given `Fin q` field or provide an extension-coordinate equivalence over that presentation. Its trace-dual certificate may help prove nonvanishing, but does not by itself provide the required `Fin q` matrices or fibre count. No division by `d` is needed in the proof route above.

A related classical case is Couveignes, *Kummer theory for finite fields*, slide 10: for `𝔽_q/𝔽_p`, the quotient by `x ↦ x^p − x` is identified with `𝔽_p` by the absolute trace. The requested relative `q`-power statement on `𝔽_{q^d}` is not that exact statement; it uses the same trace-kernel argument. See [Artin–Schreier for finite fields](https://lfant.math.u-bordeaux.fr/seminar/slides/2017-09-06T09%3A00--Jean-Marc_Couveignes.pdf#page=10). Both finite-field statements are distinct from the sheaf exact sequence in the [Stacks Project, Section 59.63](https://stacks.math.columbia.edu/tag/0A3J).

## Verification

The current branch is `atg12-compound`, based at `35af1f0` (`Fifth roots of golden units with 5 | im`). The tree was clean before checking. Agda 2.10.0 successfully checked `src/LinearAlgebra/OrbitBasis.agda` with `--safe --without-K`; inputs were copied to `/tmp/qla15-check` because the shared standard-library checkout is read-only. This only rechecks an existing module; none of the requested new theorems has been verified.

The initial `--no-write-interfaces` attempt was stopped after it began rechecking the standard library from source and produced extensive warnings. The writable-copy check completed successfully. No dependency, branch, or Git history was changed.

## Next milestone

Add the base-field coordinate bridge and finite-field trace nonvanishing result as a small compiling milestone. Then prove and test the exact sequence, including the characteristic-divides-`d` case and executable examples. Proceed to semilinear algebra only after that milestone verifies. Generic Smith normal form remains unassessed beyond the existing `Algebra.EuclideanDomain` and integer Smith modules.
