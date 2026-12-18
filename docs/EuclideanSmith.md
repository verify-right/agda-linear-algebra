# Smith normal form over a Euclidean domain

Every matrix A over a Euclidean domain can be written

    U · A · V = D,     U, V invertible,     D diagonal,

with each diagonal entry of D dividing the next. The diagonal entries are the invariant factors; they determine the cokernel of A, hence the classification of finitely generated modules over the ring.

References: H. J. S. Smith, *On systems of linear indeterminate equations and congruences*, Phil. Trans. R. Soc. 151 (1861), 293–326; S. Lang, *Algebra*, rev. 3rd ed., GTM 211, Ch. XIII, Theorem 4.2 (elementary divisors over a principal ring).

## What the ring must provide

`Algebra.EuclideanDomain.Euclidean` asks for a measure ν : R → ℕ, decidable equality to 0, and division with remainder: for b ≠ 0, a = b·q + r with r = 0 or ν r < ν b. That is enough for the extended Euclidean algorithm (`gcd-cert`).

Smith normal form needs two more conditions on the measure ([EuclideanMeasure](../src/Algebra/EuclideanMeasure.agda)):

| condition | statement | used for |
|---|---|---|
| `ν-cong` | a ≈ b ⇒ ν a = ν b | ν is a measure of the element, not of its representation |
| `ν-mul` | ν a ≤ ν (a·b) for a, b ≠ 0 | deciding divisibility |
| `strict` | b ∣ a, a ≠ 0, a ∤ b ⇒ ν b < ν a | termination |

`ν-cong` is not automatic: over F[X] polynomials are coefficient lists, and `[0]` and `[]` are equal polynomials of different lengths. The measure must therefore be 1 + degree, not the list length.

**Divisibility is decidable** from these ([EuclideanSmith](../src/Algebra/EuclideanSmith.agda): `div?`): divide and test the remainder. If the remainder r is nonzero but a divided b, then r = b − a·q = a·(y − q) would be a nonzero multiple of a with ν r < ν a, contradicting `ν-mul`.

## The algorithm

Given A with some nonzero entry, move it to the top left by swapping a column and then a row (`front`), and run the pivot loop (`loop`):

1. If the pivot does not divide some entry below it, replace the two rows by the Bézout combination of the pivot and that entry. The new pivot is their gcd.
2. Likewise for the row to the right of the pivot.
3. Otherwise clear the first row and column by subtracting multiples of the pivot (`sweep-rows`, `sweep-cols`).
4. If the pivot divides every remaining entry, stop. If not, add the offending row to the first row and go back to step 1.

Then recurse on the interior block, and prepend the pivot with `corner`.

**Termination.** Each Bézout step replaces the pivot a by a gcd g of a and some b that a does not divide. Then g ∣ a, and a ∤ g — otherwise a ∣ g ∣ b. So `strict` gives ν g < ν a. The loop runs on ν of the pivot as fuel, so it is structurally terminating; no well-founded recursion is needed.

**Output.** `smith A` returns D, a certificate `Equivalent A D` holding U, V, their inverses and U·A·V = D, and a proof that D is in Smith form. From the form: off-diagonal entries vanish (`off-diagonal`), and the first diagonal entry divides every later entry (`chain`). The divisibility chain survives the recursion because a divisor of every entry of a matrix divides every entry of U·A·V (`∥-sandwich`).

## Instances

**ℤ** ([EuclideanInstance](../src/Integer/EuclideanInstance.agda)) with ν = absolute value. `strict` holds because a = b·x with x not a unit forces |x| ≥ 2. The worked example [EuclideanSmithExample](../src/Integer/EuclideanSmithExample.agda) runs the algorithm on [[2, 4], [6, 8]] and checks the result and the certificate by evaluation.

**F[X]** for a discrete field F ([PolynomialEuclidean](../src/Algebra/PolynomialEuclidean.agda)) with ν = 1 + degree. Division is `Algebra.Polynomial.Euclid.divide`; `ν-mul` and `strict` follow from deg(a·b) = deg a + deg b over a domain, together with the fact that a nonzero constant is a unit. [PolynomialSmithExample](../src/Algebra/PolynomialSmithExample.agda) computes the Smith form of [[X, 1], [X², X]] over 𝔽₂, which is diag(1, 0) since the determinant vanishes and the entry 1 is a unit.

## Normalizing the pivots

The algorithm returns nonzero pivots, but cannot choose among associates: over ℤ it may return −4 where 4 is wanted. A **normalizer** repairs this ([EuclideanSmithNormal](../src/Algebra/EuclideanSmithNormal.agda)). Fix a predicate P on the ring. A `Normalizer` gives, for each nonzero a, a unit u with u·a nonzero and satisfying P.

`normalize` then turns any Smith form into one whose pivots all satisfy P, and `smith-normal` composes it with the algorithm. Two facts make this work:

- scaling the pivot row by a unit is an invertible row operation (`scale-row`), so the equivalence certificate survives;
- an associate of a divisor is a divisor — from x = d·y and u·u⁻¹ = 1, x = (u·d)·(u⁻¹·y) (`∥-unit`) — so the divisibility chain survives.

Over ℤ the units are ±1 and P is positivity ([SmithPositive](../src/Integer/SmithPositive.agda)): `smith-normal positive` returns diag(2, 4) on [[2,4],[6,8]], with its certificate checked by evaluation.

## Uniqueness of the invariant factors

Smith forms are not unique as matrices, but their pivots are determined up to units. The proof is by **determinantal divisors** ([SmithDivisors](../src/Algebra/SmithDivisors.agda)). Write prefix k = d₀·d₁·…·d_{k−1}, the product of the first k pivots, and 0 past the rank. Then prefix k is a greatest common divisor of the k × k minors of A:

- **it divides them all** (`Divisors.divides`). A k × k minor of A = X·D·Y is a compression L·D·R, which the Cauchy–Binet formula expands into a sum of terms, each a product of k entries taken from k distinct rows of D in increasing order. The i-th pivot divides every entry of D from row i on (`row`), so each term is divisible by d₀·…·d_{k−1} (`terms`), and so is the sum (`compression`).
- **every common divisor divides it** (`Divisors.greatest`). The leading k × k minor of a Smith form is exactly prefix k (`leading`, by repeated block expansion along the corner), and it is a compression of A, so any common divisor of the minors divides it (`transport`).

A gcd depends only on the matrix. Hence two Smith forms of one matrix have prefix products that divide each other — they are associates (`associate`). Taking ratios, the invariant factors themselves are determined up to units.

This reuses the generic Cauchy–Binet formula of `Matrix.CauchyBinet` and the minors of `Matrix.Compound`; both were already stated over an arbitrary commutative ring.

## Presentations

A matrix A presents the module coker A = Rⁿ / (rows of A). Two matrices presenting the same module need not be equivalent — they may have different numbers of rows — so their Smith forms need not even have the same shape. What is invariant is the sequence of determinantal divisors ([SmithPresentation](../src/Algebra/SmithPresentation.agda)).

`Through A B` says B = U·A: every relation of B follows from the relations of A. Then every minor of B is a compression of A, so the divisors of A divide those of B (`monotone`). When each presents the other, the divisors are associates (`same-prefix`).

Going from the divisors to the individual invariant factors means cancelling the products, which needs cancellation in the ring and a canonical choice among associates. Neither is available in an arbitrary Euclidean domain. `Integer.PresentationFactors` takes that step for ℤ, where the factors are natural numbers.

## Relation to `Integer.Smith`