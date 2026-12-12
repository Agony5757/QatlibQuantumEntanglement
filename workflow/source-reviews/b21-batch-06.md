# B21 batch 6 source obligations

The [roster](../batch-roster.json) fixes B21 #41–#48 in the original
field order. The [receipt](../source-receipts/batch-06.json) records
the eight editions, PDF digests and licenses. A second empty cache
reproduced all eight hashes with the pinned QAtlas client. The
[ordinary consumer](../../verification/B21Batch06Consumer.lean)
calls a result from each of the eight Papers.

## GenuineXWit15 · 1510.03620v2

- Theorem 3.3, (vi)⇒(iv). For a cut with one qubit as the
  transposed factor, take an involutive pairing of the other
  factor's labels and nonnegative real diagonals. Assign each
  block a radius given by the square root of the diagonal
  product. Split a coherence into the part within that radius
  and its excess. The assumed pair budget permits the excess to
  move to the partner block of a positive matrix. The other
  positive matrix uses the remaining diagonal budgets. The
  partial transpose restores the required excesses in the
  original blocks. This gives the decomposition for all complex
  coherences, including cases with zero radii or zero coherences.
- The full all-cuts characterization for larger cuts and the
  optimality classification in Theorem 4.1 remain open.

## MirrorOptimal22 · 2212.14820v1

- Proposition 3 and Eqs. (22)–(23). For equal finite factors the
  partial transpose of the maximally entangled projector is
  the flip divided by dimension. At the source's shift the
  mirrored matrix is positive semidefinite and kills each
  matching computational product ket. This gives a saturating
  product direction and excludes positive definiteness in
  nonempty dimension, correcting the wording after Eq. (21).
- The arbitrary Schmidt-coefficient proof in Proposition 3,
  the other optimal families and the conjecture remain open.

## XStateVol24 · 2412.20979v2

- Sections 2.2–2.3. In the qubit–qudit antidiagonal model,
  relabel each complementary pair into a two-dimensional
  Hermitian block. Its exact PSD criterion includes nonnegative
  diagonal entries and a squared coherence at most their
  product. The partial transpose exchanges the partner
  coherences and conjugates them. Simultaneous positivity and PPT
  are equivalent to the minimum of the two diagonal products
  bounding each squared coherence.
- The general two-larger-factor geometry and the Hilbert–Schmidt
  volume integration, including the reported ratios, remain open.

## MdiWitness12 · 1210.8037v2

- Equations (1)–(5). The trusted states and local shares use
  measurement order and arbitrary positive local outcome effects.
  Each separable decomposition gives a separable effective
  operator. Pairing it with the supplied witness expansion yields
  the nonnegative linear score.
- Equations (6)–(7). For arbitrary shared matrices, ideal Bell
  projections give the witness expectation divided by the two
  local dimensions. With nonempty local spaces the sign of the
  physical score is exactly the sign of the witness expectation.
  The abstract result assumes the witness and its trusted-state
  decomposition. Their existence for every entangled state, the
  multipartite protocol and loss behavior remain open.
- The effective trace and Bell projection proofs are now in
  the shared MDI measurement module. The nonlinear MDI Paper
  retains its original statements and uses the shared proofs.

## SicWitness20 · 2011.01705v1

- Equation (1) and the centered step in Theorem 1. For the qubit
  tetrahedron the second moment of the measurement coordinates
  equals one quarter plus the squared Bloch length divided by
  twelve. Centering at one quarter gives the squared Bloch
  length divided by twelve, hence an upper bound of one twelfth.
- Examples 1–2. Under the standard SIC second tensor moment,
  Eq. (5)'s literal untransposed operator is positive semidefinite.
  The transpose on the first factor maps the flip term to the
  maximally entangled projector times the dimension. The
  resulting score is negative precisely above the reported
  isotropic threshold for local dimension greater than one. For
  the tetrahedral qubit matrices the second moment is computed
  entrywise and the consumer checks detection at one half.
- The general rotated positive-map theorem, the complete
  tight-frame derivation in arbitrary dimensions, and the
  other examples remain open.

## Chessboard08 · 0801.4953v1

- Section 3.1 and Appendix A, Eq. (3.7). For the first polygonal
  sign choice the three product coordinates obey an exact
  sum-of-absolute-values upper bound of one on the three Bloch
  balls. The proof multiplies the two transverse coordinate
  pairs, bounds their combined squared length and applies
  finite Cauchy–Schwarz. This proves each indicated supporting
  half-space for these product coordinates.
- The operator realization, other sign and witness families,
  attainability, nonlinear envelopes, and the chessboard
  detection statistics remain open.

## Ultrafine18 · 1803.11065v1

- Section 3, Lemmas 3.1–3.2. For finite matrix expectations,
  constrain the state set by an upper trace bound. If the original
  and rotated tests attain their maxima on the boundary, the
  original boundary optimizer also maximizes the rotated test,
  with the stated affine maximum. On trace-one inputs in the
  constrained half-space, decreasing the rotation below one
  preserves a negative score.
- Equations (10)–(11). The scaled trace score as the rotation
  tends to minus infinity converges to the score of the stated
  limiting expression. The proofs use supplied boundary
  optimizers. Their existence on general separable sets, the full
  operator-norm limit and the experimental comparisons remain open.

## MdiInputNoise20 · 2012.09089v1

- Section III, Theorem 1. A uniform trace adjoint that sends
  every positive product effect to a separable operator sends
  finite separable mixtures to separable operators by linearity.
  For a single noise map on every trusted input, the finite
  measured score equals the witness pairing with that adjoint
  applied to the effective measurement operator. A separable
  effective effect therefore yields the nonnegative score.
- The physical assembly of the noisy joint effect, nonuniform
  maps and the concrete false-detection examples in §IV remain open.
