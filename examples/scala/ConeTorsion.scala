// The Euler characteristic of a mapping cone, and torsion bases, over the integers at a prime p.
//
// A complex X in degrees 1, ..., N is given by d(0), ..., d(N), where d(i) : X_{i+1} -> X_i acts on rows and X_0 = X_{N+1} = 0.
// H_i = ker d(i) / row d(i+1), and chi X N = len H_0 - len H_1 + ... (N terms), len the length of the p-primary torsion.
//
// Test 1. For a chain map f : C -> D, Cone_i = D_i + C_{i-1} with differential [d_D 0 ; f -d_C]. If C and D have finite
//   homology, then   chi (Cone f) (N+1) = chi D N - chi C N.
// Test 2. Let S_i be unit rows such that S_i*d(i) is a maximal independent set of rows of d(i). If X has finite homology,
//   Delta_i = [S_{i+1}*d(i+1) ; S_i] is square, det Delta_i /= 0, and chi X N is the alternating sum of v(det Delta_i).
// Finite homology is needed in Test 1: for p : Z -> Z between complexes in degree 1, chi is 1 for the cone and 0 for C and D.
// These are numerical tests, not proofs. Uses the matrix functions of SixTermLengths.scala.
// References: C. Weibel, An Introduction to Homological Algebra, 1.5 (cone);
//   J. Milnor, Whitehead torsion, Bull. AMS 72 (1966), section 3, https://doi.org/10.1090/S0002-9904-1966-11484-2.
object ConeTorsion {
  import SixTermLengths.{Mat, coker, kernel, valuation}

  def zero(m: Int, n: Int): Mat = Mat(Vector.fill(m)(Vector.fill(n)(BigInt(0))), n)
  def scalar(n: Int, k: BigInt): Mat = Mat(Vector.tabulate(n, n)((i, j) => if (i == j) k else BigInt(0)), n)
  def beside(a: Mat, b: Mat): Mat = Mat(a.rows.zip(b.rows).map { case (x, y) => x ++ y }, a.cols + b.cols)
  def add(a: Mat, b: Mat): Mat = Mat(a.rows.zip(b.rows).map { case (x, y) => x.zip(y).map { case (s, t) => s + t } }, a.cols)

  final case class Complex(d: Vector[Mat]) {
    def dim(i: Int): Int = if (i < d.size) d(i).cols else d(i - 1).rows.size
    def degrees: Int = d.size - 1
    def homology(p: Int, i: Int): SixTermLengths.Size = {
      val k = kernel(d(i))
      coker(p, kernel(k.stack(d(i + 1).negate)).takeCols(k.rows.size))
    }
    def finite: Boolean = (0 until degrees).forall(homology(2, _).rank == 0)
    def chi(p: Int): Int = alternating((0 until degrees).map(homology(p, _).len))
  }
  def alternating(xs: Seq[Int]): Int = xs.zipWithIndex.map { case (x, i) => if (i % 2 == 0) x else -x }.sum

  /** f(i) : C_i -> D_i for i = 0, ..., N+1. */
  def cone(c: Complex, d: Complex, f: Vector[Mat]): Complex = {
    val n = c.degrees
    val shifted = zero(c.dim(0), 0) +: c.d.map(_.negate)
    val target = d.d :+ zero(0, d.dim(n + 1))
    Complex(Vector.tabulate(n + 2)(i =>
      beside(target(i), zero(target(i).rows.size, shifted(i).cols)).stack(beside(f(i), shifted(i)))))
  }

  def det(m: Mat): BigInt =
    if (m.rows.isEmpty) 1
    else m.rows.indices.map(i => (if (i % 2 == 0) 1 else -1) * m.rows(i)(0) *
      (if (m.rows(i)(0) == 0) BigInt(0) else det(Mat(m.rows.patch(i, Nil, 1).map(_.tail), m.cols - 1)))).sum

  /** Unit rows that select a maximal independent set of rows of m. */
  def basisRows(m: Mat): Mat = {
    val chosen = m.rows.indices.foldLeft(Vector.empty[Int])((s, i) =>
      if (kernel(Mat((s :+ i).map(m.rows), m.cols)).rows.isEmpty) s :+ i else s)
    Mat(chosen.map(scalar(m.rows.size, 1).rows), m.rows.size)
  }
  def deltas(x: Complex): Vector[Mat] = {
    val s = x.d.map(basisRows)
    Vector.tabulate(x.degrees)(i => (s(i + 1) * x.d(i + 1)).stack(s(i)))
  }

  final class Samples(random: scala.util.Random) {
    def small(m: Int, n: Int): Mat = Mat(Vector.fill(m)(Vector.fill(n)(BigInt(random.nextInt(5) - 2))), n)
    def unimodular(n: Int): (Mat, Mat) = (1 to 2 * n).foldLeft((scalar(n, 1), scalar(n, 1))) { case ((u, v), _) =>
      val (i, j, q) = (random.nextInt(n), random.nextInt(n), BigInt(random.nextInt(3) - 1))
      if (i == j) (u, v) else {
        def e(q: BigInt) = Mat(scalar(n, 1).rows.updated(i, scalar(n, 1).rows(i).updated(j, q)), n)
        (e(q) * u, v * e(-q))
      }
    }
    /** r(i) copies of k : Z -> Z from degree i+2 to degree i+1, with random k /= 0, after random changes of basis. */
    def exact(r: Vector[Int]): Complex = {
      val ranks = 0 +: r :+ 0
      val dims = ranks.zip(ranks.tail).map { case (a, b) => a + b }
      val bases = dims.map(n => if (n == 0) (zero(0, 0), zero(0, 0)) else unimodular(n))
      val inner = Vector.tabulate(r.size)(i => {
        val plain = Mat(Vector.tabulate(dims(i + 1), dims(i))((a, b) =>
          if (a < r(i) && b == dims(i) - r(i) + a) BigInt(1 + random.nextInt(8)) else BigInt(0)), dims(i))
        bases(i + 1)._1 * plain * bases(i)._2
      })
      Complex(zero(dims(0), 0) +: inner :+ zero(0, dims.last))
    }
    /** d_C*h + h*d_D, plus k times the identity if C = D. */
    def chainMap(c: Complex, d: Complex, k: BigInt): Vector[Mat] = {
      val n = c.degrees
      val h = Vector.tabulate(n + 1)(i => small(c.dim(i), d.dim(i + 1)))
      Vector.tabulate(n + 2) { i =>
        val up = if (i <= n) h(i) * d.d(i) else zero(c.dim(i), d.dim(i))
        val down = if (i > 0) c.d(i - 1) * h(i - 1) else zero(c.dim(i), d.dim(i))
        val both = add(up, down)
        if (c == d) add(both, scalar(c.dim(i), k)) else both
      }
    }
    def ranks: Vector[Int] = Vector.fill(2)(random.nextInt(3))
    def multiplier: BigInt = BigInt(random.nextInt(5))
  }

  def main(args: Array[String]): Unit = {
    val p = 2
    val point = Complex(Vector(zero(1, 0), zero(0, 1)))
    val times = cone(point, point, Vector(zero(0, 0), scalar(1, p), zero(0, 0)))
    println(s"p : Z -> Z, not finite: chi cone = ${times.chi(p)}, chi D - chi C = ${point.chi(p) - point.chi(p)}")
    assert(times.finite && !point.finite && times.chi(p) == 1 && point.chi(p) == 0)

    val samples = new Samples(new scala.util.Random(1))
    val trials = Vector.tabulate(1000) { i =>
      val c = samples.exact(samples.ranks)
      val d = if (i % 2 == 0) c else samples.exact(samples.ranks)
      val f = samples.chainMap(c, d, samples.multiplier)
      assert((0 to c.degrees).forall(i => c.d(i) * f(i) == f(i + 1) * d.d(i)))
      (c, d, cone(c, d, f))
    }
    assert(trials.forall { case (c, d, k) => c.finite && d.finite && k.finite && k.chi(p) == d.chi(p) - c.chi(p) })
    println(s"cone formula: ${trials.size} chain maps, ${trials.count { case (_, _, k) => k.chi(p) != 0 }} with chi(cone) /= 0")

    val complexes = trials.flatMap { case (c, d, k) => Vector(c, d, k) }
    assert(complexes.forall { x =>
      val ds = deltas(x)
      ds.forall(m => m.rows.size == m.cols && det(m) != 0) && alternating(ds.map(m => valuation(p, det(m)))) == x.chi(p)
    })
    println(s"torsion bases: ${complexes.size} complexes")
  }
}
