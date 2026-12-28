// The six-term sequence of a composite, over the integers at a prime p.
//
// Row convention of Freyd.Presentation: F (a x b) is x -> xF, G (b x c) is y -> yG, and g after f is F*G.
//   0 -> ker f -> ker gf -> ker g -> coker f -> coker gf -> coker g -> 0
// The image of ker g -> coker f is X = ker g / (ker g meet im f). It is presented as in
// Freyd.RelativeImage.Relative F K, where the rows of K span ker g: the relations of X are the U with U*K in row(F).
//
// Each module is reported as (rank, len): its free rank and the length of its p-primary torsion.
// The program tests   len(coker gf) + len X = len(coker f) + len(coker g).
//   * If coker f is torsion (rank F = b), the law holds in every random trial.
//   * Without that hypothesis it fails; `f = (p,1), g = first projection` admits no natural-number correction.
// These are numerical tests, not proofs.
// Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, sections 7 and 9.
object SixTermLengths {
  type Row = Vector[BigInt]
  final case class Mat(rows: Vector[Row], cols: Int) {
    def *(that: Mat): Mat = Mat(rows.map(r => Vector.tabulate(that.cols)(j =>
      r.indices.map(k => r(k) * that.rows(k)(j)).sum)), that.cols)
    def stack(that: Mat): Mat = Mat(rows ++ that.rows, cols)
    def negate: Mat = Mat(rows.map(_.map(-_)), cols)
    def takeCols(k: Int): Mat = Mat(rows.map(_.take(k)), k)
    def transpose: Mat = Mat(Vector.tabulate(cols)(j => rows.map(_(j))), rows.size)
  }
  def mat(cols: Int)(rows: Vector[Int]*): Mat = Mat(rows.toVector.map(_.map(BigInt(_))), cols)

  private def axpy(q: BigInt, x: Row, y: Row): Row = y.zip(x).map { case (b, a) => b - q * a }

  /** Row echelon form of the first `cols` columns; the remaining columns record the operations. */
  @annotation.tailrec
  def echelon(todo: Vector[Row], done: Vector[Row], col: Int, cols: Int): (Vector[Row], Vector[Row]) =
    if (col == cols) (done, todo)
    else {
      val (nonzero, zero) = todo.partition(_(col) != 0)
      if (nonzero.isEmpty) echelon(todo, done, col + 1, cols)
      else {
        val pivot = nonzero.minBy(_(col).abs)
        val at = nonzero.indexOf(pivot)
        val others = nonzero.patch(at, Nil, 1).map(r => axpy(r(col) / pivot(col), pivot, r))
        if (others.forall(_(col) == 0)) echelon(others ++ zero, done :+ pivot, col + 1, cols)
        else echelon((pivot +: others) ++ zero, done, col, cols)
      }
    }

  /** Rows spanning { x : xM = 0 }. */
  def kernel(m: Mat): Mat = {
    val n = m.rows.size
    val augmented = m.rows.zipWithIndex.map { case (r, i) => r ++ Vector.tabulate(n)(j => BigInt(if (i == j) 1 else 0)) }
    Mat(echelon(augmented, Vector.empty, 0, m.cols)._2.map(_.drop(m.cols)), n)
  }

  /** Nonzero diagonal entries of an equivalent diagonal matrix, by alternating row and column reduction. */
  @annotation.tailrec
  def diagonal(m: Mat): Vector[BigInt] = {
    val reduced = Mat(echelon(m.rows, Vector.empty, 0, m.cols)._1, m.cols)
    val entries = reduced.rows.map(_.filter(_ != 0))
    if (entries.forall(_.size == 1) && reduced.transpose.rows.forall(_.count(_ != 0) <= 1)) entries.map(_.head.abs)
    else diagonal(reduced.transpose)
  }

  def valuation(p: Int, x: BigInt): Int = Iterator.iterate(x)(_ / p).takeWhile(_ % p == 0).size

  final case class Size(rank: Int, len: Int)
  def coker(p: Int, m: Mat): Size = {
    val d = diagonal(m)
    Size(m.cols - d.size, d.map(valuation(p, _)).sum)
  }

  final case class SixTerms(kerF: Size, kerGF: Size, kerG: Size, cokerF: Size, cokerGF: Size, cokerG: Size, x: Size) {
    def lawHolds: Boolean = cokerGF.len + x.len == cokerF.len + cokerG.len
    def ranksExact: Boolean =
      kerF.rank - kerGF.rank + kerG.rank - cokerF.rank + cokerGF.rank - cokerG.rank == 0
  }

  def sixTerms(p: Int, f: Mat, g: Mat): SixTerms = {
    def free(m: Mat) = Size(kernel(m).rows.size, 0) // a submodule of a free module over Z is free
    val k = kernel(g)
    val relations = kernel(k.stack(f.negate)).takeCols(k.rows.size)
    SixTerms(free(f), free(f * g), free(g), coker(p, f), coker(p, f * g), coker(p, g), coker(p, relations))
  }

  def show(name: String, s: SixTerms): Unit = {
    def z(t: Size) = s"(${t.rank},${t.len})"
    println(s"$name: ker f ${z(s.kerF)}, ker gf ${z(s.kerGF)}, ker g ${z(s.kerG)}, " +
      s"coker f ${z(s.cokerF)}, coker gf ${z(s.cokerGF)}, coker g ${z(s.cokerG)}; X ${z(s.x)}; " +
      s"${s.cokerGF.len} + ${s.x.len} ${if (s.lawHolds) "=" else "/="} ${s.cokerF.len} + ${s.cokerG.len}")
  }

  def main(args: Array[String]): Unit = {
    val p = 2
    val square = sixTerms(p, mat(1)(Vector(2)), mat(1)(Vector(4)))
    val correction = sixTerms(p, mat(2)(Vector(2, 0), Vector(0, 2)), mat(1)(Vector(1), Vector(0)))
    val complex = sixTerms(p, mat(2)(Vector(2, 0)), mat(1)(Vector(0), Vector(2)))
    val noCorrection = sixTerms(p, mat(2)(Vector(2, 1)), mat(1)(Vector(1), Vector(0)))
    show("f = 2, g = 4", square)
    show("f = 2I, g = first projection", correction)
    show("f = (2,0), g = (0,2)^T", complex)
    show("f = (2,1), g = first projection", noCorrection)
    assert(square.lawHolds && square.x.len == 0)
    assert(correction.lawHolds && correction.x.len == 1)
    assert(!complex.lawHolds)
    assert(noCorrection.cokerGF.len > noCorrection.cokerF.len + noCorrection.cokerG.len)

    val random = new scala.util.Random(1)
    def sample(a: Int, b: Int): Mat =
      Mat(Vector.fill(a)(Vector.fill(b)(BigInt(random.nextInt(9) - 4))), b)
    val trials = Vector.fill(3000) {
      val (a, b, c) = (1 + random.nextInt(4), 1 + random.nextInt(3), 1 + random.nextInt(3))
      sixTerms(p, sample(a, b), sample(b, c))
    }
    val (torsion, other) = trials.partition(_.cokerF.rank == 0)
    assert(trials.forall(_.ranksExact))
    assert(torsion.forall(_.lawHolds))
    println(s"coker f torsion: ${torsion.size} trials, law holds in all; " +
      s"${torsion.count(_.x.len > 0)} with nonzero correction, ${torsion.count(_.cokerG.rank > 0)} with coker g not torsion")
    println(s"coker f not torsion: ${other.size} trials, law fails in ${other.count(!_.lawHolds)}")
  }
}
