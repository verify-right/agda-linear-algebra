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

## Relation to `Integer.Smith`

`Integer.Smith` is an independent development specific to ℤ. It returns **positive** pivots, because over ℤ one can choose a canonical representative among associates. The generic algorithm cannot: over an arbitrary Euclidean domain there is no such choice, so its pivots are only guaranteed nonzero. Concretely, on [[2, 4], [6, 8]] the generic algorithm returns diag(2, −4) where `Integer.Smith` returns diag(2, 4). Both are valid Smith forms.

The two developments are not merged; `Integer.Smith` is not re-derived from the generic one.
