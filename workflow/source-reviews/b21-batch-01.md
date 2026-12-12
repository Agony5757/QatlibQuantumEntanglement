# B21 batch 1 source obligations

The [batch roster](../batch-roster.json) fixes the eight original PDFs, work
identifiers, versions, SHA-256 digests, and reading sequence. All eight PDFs
reproduced those digests on this pass. References to appendices below are to
appendices inside those PDFs. The upstream proof reference is Qatlib
`5d52b36c7d971c91b333adb9fa74cdfd7024288c`.

## BlochSep25 · 0910.3822v2

- Section 2, Eqs. (4)–(8), pp. 4–5. For a normalized pure two-qubit vector,
  use the computational-basis coefficient matrix $A$. The concurrence in
  Eq. (7) is $2|\det A|$. The first marginal has eigenvalues
  $(1\pm\sqrt{1-C^2})/2$, and the second-factor partial transpose of the
  rank-one projector has these eigenvalues and $\pm C/2$, with multiplicity.
  Use Qatlib's `bipartiteMatrix`, `outerProduct`, and `PartialTranspose`.
  The leaf consumer evaluates the determinant formula for a normalized
  two-qubit vector. Keep the zero-concurrence and repeated-root cases.
- Section 2 also treats arbitrary mixed two-qubit density operators.
  A negative partial-transpose determinant certifies entanglement via
  Qatlib's implication from separability to PPT. The reverse direction
  for general mixed states uses the Lewenstein–Sanpera argument and
  remains open.
- Section 3 and Appendix A, Eqs. (20), (24)–(46), (56)–(57). The
  spin-flipped matrix product, sorted nonnegative eigenvalues, and quartic
  coefficient identities enter the arbitrary mixed-state determinant
  criterion. Section 4, Eqs. (47)–(55), gives a rank-two mixture as a
  separate target. The local determinant-one rotations take any
  normalized product ket in Eq. (47) to the first computational state.
  They preserve pure-state concurrence and the partial-transpose
  determinant. Equation (55) then holds for all such mixtures, and
  the negative determinant is equivalent to entanglement within this
  family. The ordinary consumer uses the product ket with both local
  labels equal to one. The general spin-flip spectral calculation
  remains open.

## TwoQubitPpt09 · 2510.24110v2

- Section III A, Eqs. (1)–(6), and Appendix C.1. The proof uses arbitrary finite
  positive local dimensions, orthogonal local operator bases with the
  identity as the first element, traceless remaining elements, and the
  specified local Hilbert–Schmidt normalizations. The product
  factorization and the local Frobenius bound of Lemma 1 give the
  trace-norm bound of Theorem 1 for a finite convex mixture of product
  density operators. Bessel's inequality applies to the adjoints of
  the local traceless observables. The consumer instantiates distinct
  local dimensions in Qatlib's separable-mixture model.
- Sections III B and IV and the corresponding appendices give relation
  and multipartite claims. Distinguish the generalized matricizations,
  full separability, and mixtures over distinct partitions for
  biseparability. Leave these as separate proof obligations. The stable
  Paper ID predates the current description and the source concerns
  generalized Bloch-tensor criteria.

## SymWit09 · 0908.3679v3

- Section 2, Observation 1, Eqs. (1)–(7). For a bipartite matrix over two
  copies of a finite basis whose range is in the symmetric subspace,
  left multiplication of its realignment by the flip equals Alice's
  partial transpose and equals the correlation matrix in the matrix-unit
  basis. Use the row-swap identity in Eq. (6), finite matrix units, and
  trace pairing. The leaf consumer composes both equalities on two
  three-dimensional factors.
- Observation 2. A negative eigenvalue of the partial transpose yields
  a normalized Hermitian observable with a negative same-observable
  correlation. The proof uses the adjoint-invariant real subspace of
  vectorized observables. Each normalized Hermitian observable has
  correlation at least the minimum eigenvalue of the partial transpose.
  An observable constructed from a fixed vector in the minimum
  eigenspace attains the bound. Observation 5 remains open.
- Observation 3. The tensor square of the positive-Y qubit state is
  positive, trace one, PPT, and supported on the symmetric subspace.
  With the Pauli-Y observable, the first-observable-transposed
  expectation is exactly minus one. This is a counterexample to the
  claimed nonnegativity. The ordinary consumer checks both PPT and
  the negative expectation.
- Sections 3–4, Eqs. (13), (14), (22)–(23). For a supplied symmetric
  same-observable expansion, the correlations are weighted squares.
  Under trace orthogonality the expansion is PPT exactly when its
  coefficients are nonnegative. For nonnegative coefficients the score
  of an identical local mixture is bounded by some component's score.
  Existence of the decomposition in the source's full scope and the
  specific numerical witness remain open. Swap invariance by conjugation
  alone is weaker than symmetric support.
- Observation 4, Eqs. (10)–(11). Centering each observable by its
  marginal gives the connected correlation. For a trace-one state
  supported on the symmetric subspace and a Hermitian family spanning
  all local Hermitian operators over the reals, the covariance matrix,
  the correlation matrix, and the partial transpose are positive
  semidefinite under equivalent conditions.
  The ordinary two-qubit consumer uses a four-observable family with
  that spanning condition.

## TensorWit14 · 1403.3711v3

- Section 2, Definition 1, Eqs. (1)–(3), Theorem 1. Let $W$ be Hermitian
  and nonnegative in trace pairing with every separable density
  operator, with strictly negative pairing on some density operator.
  For finite local dimensions, group the extension across
  $(A'A)\mid(BB')$. Gram factorizations of the PSD auxiliary factors
  reduce the nonnegative part to contractions of local positive
  operators. For strict detection, the proof constructs an extended
  density using maximally mixed auxiliary states.
- Eq. (3) gives the zero operator if either ancillary factor is zero.
  Theorem 1 as written allows this case. Its strict detection conclusion
  requires each ancillary factor to be nonzero, in addition to being
  PSD. Norm and trace factors must use the same normalization as the
  witness/state pairing.
- Theorem 2 follows by compressing a proposed decomposition to fixed
  ancillary basis vectors with positive diagonal entries. For Theorem 3,
  lifting the zero-expectation product vectors along each ancillary
  basis pair preserves their zero trace pairing and spans the expanded
  space. First-subsystem partial transposition also gives the transposed
  variant. Theorem 4 and the measurement-device-independent
  interpretation in Section 3 remain open.

## MdiNonlin21 · 2106.05796v2

- Sections II–III, Eqs. (1)–(5). The joint Born trace on the finite
  separable decomposition equals the product pairing of Eq. (4).
  The effective operators are positive for any positive local outcome
  operators. The maximally mixed reference probability times $d_A d_B$
  equals $K$, the real trace of the effective operator.
- When $K>0$, the conditioned operator is separable and has unit trace.
  Equation (3) is nonnegative when the supplied positive scalar bounds
  squared overlaps with normalized product states and the three
  trusted-input decompositions hold. The proof bounds the quadratic
  correction of Eq. (2) with the product decomposition and weighted
  Cauchy–Schwarz. Zero effective trace gives the zero effective operator.
- If the maximally mixed reference probability is zero, every input in
  the same separable model has zero joint-outcome probability.
- Equation (6) holds with the two normalized maximally entangled
  projections. For any trace-one shared matrix, the joint Born
  probability for each input equals the ideal trace pairing divided
  by $d_A d_B$. The reference scale equals $1/(d_A d_B)$, yielding
  exactly the scaled nonlinear functional and the same negative-sign
  detection. The ordinary consumer uses local dimensions two and three
  for the physical Born pairing, separable-state sign, and ideal
  detection. The largest-Schmidt-coefficient identification and the
  Section IV positive-map examples remain open.

## MubWit15 · 1507.06979v5

- Section 2, Eqs. (5) and (7)–(14). Partial transposition exchanges
  off-diagonal weight differences within disjoint two-by-two blocks.
  The seven specified cuts have the 28 numbered four-weight sets, and
  positivity is equivalent to the four inequalities of Eq. (7) for
  every set in the relevant cut.
- Section 4, Eqs. (40) and (44)–(46). The 16 weights of Eq. (44)
  yield a positive matrix of trace one, and the Lean criterion proves
  PPT for all seven cuts. Setting the mixing parameter to one in
  Eq. (40) gives the exact value $1+\sqrt{2}a_1$. The ordinary
  consumer uses cut AC and $a_1=-1$. The general product-state bound,
  optimization leading to the envelope, and thermal examples remain
  open.

## RandWit24 · 2407.18463v2

- Sections III–IV and Appendix C. The finite sign twirl gives Eq. (12)
  and preserves the infidelity of Eq. (1) in the target basis. From a
  complete positive measurement with infidelity at most $\varepsilon$,
  every tuned effect satisfies both Loewner bounds of Eq. (17).
- In the bipartite case of Eqs. (13)–(18), the ideal score is assumed
  nonnegative for a positive trace-one test state. Write
  $a=d_A\varepsilon$ and $b=d_B\varepsilon$, both at most one. The
  tuned score is bounded below by $(a+b-ab)$ times the sum of the
  negative witness coefficients. The ordinary $2\times3$ consumer
  verifies the coefficient $5\varepsilon-6\varepsilon^2$. General
  multipartite, gate-noise, and sampling estimates remain open.

## BoundWit24 · 2408.07769v1

- Sections II–III, Eqs. (1) and (7). For each single-qubit transpose
  of the eight-projector GHZ mixture, the sum of weights in each pair
  must dominate the absolute difference of weights in the pair linked
  by the transpose. The Lean criterion is an equivalence for any real
  weights. The Kay matrix has the entries of Eq. (7), is positive and
  trace one for $a\ge 2$, and has all three partial transposes positive
  exactly at $a\ge 2$ on the normalization branch $a>-1$. The ordinary
  consumer uses $a=2$ and $a=3/2$.
- Section III.A, Eq. (8). The Pauli witness has exact trace
  $(a-2(c+s))/(1+a)$ with angular coefficients $c,s$. At the source's
  $\theta=\pi/4$ choice it is strictly negative for
  $2\le a<2\sqrt{2}$. The ordinary consumer evaluates $a=2$.
- Substituting the Kay coefficients into the printed Eq. (5) gives
  $c=s=a/4$, which makes Eq. (8) zero. Section III.A reports negative
  values for that substitution, including at $a=2$. The full Pauli
  expansion, the product-state witness bound, and the other state
  families remain open.
- Track the state-preparation and measurement circuit using the
  paper's ancillas and stated readout assumptions. The IBM-device
  observations, sampling, and experimental estimates are distinct
  evidence from the algebraic witness evaluations.
