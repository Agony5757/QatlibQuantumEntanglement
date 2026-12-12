# B21 batch 3 source obligations

The [roster](../batch-roster.json) fixes B21 #17–#24 in original field
order. The [receipt](../source-receipts/batch-03.json) records the
edition, PDF digest and source license for each work. All eight
originals were reproduced from an empty cache with the pinned
QAtlas client. The proofs use independently written definitions and
citations to those originals. The auxiliary materials used for the
scope below are inside the fixed PDFs.

The [ordinary consumer](../../verification/B21Batch03Consumer.lean)
imports the leaf module of every new Paper. Proof dependencies use
the pinned Qatlib revision and its locked Lake dependencies.

## ChoiOptimal12 · 1204.6596v1

- Section I, Eqs. (1)–(2). For the printed nine-by-nine matrix (W[a,b,c]),
  the sum of the three equal-label computational vectors is an
  eigenvector of eigenvalue (a-2). At (a<2) this certifies failure
  of positive semidefiniteness. The unnormalized product of the two
  uniform local vectors has quadratic form (3(a+b+c-2)), proving
  the first necessary inequality for product nonnegativity. The
  consumer uses the original Choi parameters (a=1,b=0,c=1).
- The remaining (bc) inequality and the converse in Eq. (1), the
  decomposable cone boundary and the spanning/optimality distinctions
  in §II and Table I remain open.

## PptCost24 · 2405.09613v2

- Eqs. (5)–(6). A feasible chain includes both Loewner inequalities at
  every finite level, beginning with the partial transpose of the input.
  The trace of a feasible terminal matrix is at least the input trace.
  For every level and any trace-one PPT input, alternating the input and
  its partial transpose attains the minimum one. The consumer uses a
  (2\times3) PPT matrix at level three.
- Theorems 1 and 3 and the embedded Supplemental Material. Positive
  trace and attainment on PPT inputs leave the general error bound,
  additivity counterexample, asymptotic cost formula, and computational
  complexity as separate obligations.

## WitnessInfo23 · 2308.07744v1

- Section II, Eqs. (1)–(5). Use the joint probability law of the
  real witness value and the label. Its relative entropy against
  independent marginals, scaled by the inverse natural logarithm of
  two, is the information in bits. The sign map of Eq. (4) is measurable.
  Its action on the joint law also acts on the first marginal of the
  product of marginals, so Mathlib's data processing theorem proves
  that the sign cannot increase information. The consumer models the
  label by a Boolean and allows an arbitrary probability law.
- Sections III–IV. The estimates for specific random state and witness
  families, and any quantitative sample comparisons, remain open.

## PptIndist17 · 1702.00231v2

- Lemma 3, Eq. (1). A PPT-definite operator stays PPT-definite in the
  grouped bipartition at every positive copy count. The trace pairing
  is unchanged when both matrices are partially transposed. A positive
  definite matrix has strictly positive trace pairing with any
  nonzero positive semidefinite matrix. Thus a nonzero PPT effect has
  strictly positive pairing with the supported tensor power. The
  consumer rules out such an effect with zero pairing on two copies
  of a (2\times3) operator. This uses the grouped-power construction
  shared with PptApprox09, whose original Lean names and statements
  remain available.
- Theorem 1, Lemma 2, and Theorem 4. Connecting the zero pairing to
  support complements for general ensembles and distinguishing
  protocols, the SDP of Eq. (2), and the specific operator families
  remain open.

## MirrorWit25 · 2503.04158v1

- Section 3, Propositions 4–5, Eqs. (14)–(16). For the displayed split
  ({1,2}) and ({3,4}), use exactly the matrix normalization in
  Eq. (14). The two witness matrices sum to four times the identity.
  The two states in Eq. (15) have trace one and Gram decompositions
  before and after the first-factor partial transpose. Both respective
  expectation values are exactly (-2/5). The trace pairing on positive
  matrices and the partial-transpose trace identity rule out
  decomposability of both matrices, which the consumer uses for the
  second matrix. The stated proof of block positivity from MUB maps,
  bi-spanning optimality and the other splits remain open.

## ConvexAlgo09 · 0901.4510v1

- Section 2, Example 1, Eqs. (2.3)–(2.4). Treat the six specified
  coordinates as the corresponding products of local real Bloch
  coordinates. For each choice of signs with negative six-sign
  product, regroup the objective by the first vector. The squared
  length of the resulting coefficient vector is at most the product
  of the other two squared lengths, by an exact four-square identity.
  Cauchy–Schwarz gives the bound one on the local unit balls. A signed
  coordinate vector attains the bound. The consumer evaluates a
  choice with three of the first five sign bits set.
- The whole feasible-region characterization, mixed-state convex
  extension in operator coordinates, and the nonlinear optimization
  of Example 2 and §3 remain open.

## SkewProd12 · 1212.0082v1

- Eqs. (1a)–(1b). With the bra of the conjugated ket, the overlap is
  the ordinary bilinear pairing of the amplitudes with their image
  under two skew matrix units. It is exactly twice the chosen
  coefficient minor. If all minors vanish, choose any nonzero
  coefficient as the pivot and exhibit the two product vectors.
  The zero vector also factors. The consumer uses arbitrary
  (2\times3) coefficients in Qatlib's product-state model.
- The purity identity of Eq. (4), the convex roof for mixed inputs, and
  the multipartite use of the skew operators remain open.

## AffRealign23 · 2308.07019v6

- Section 2.2, Theorem 1 and Eqs. (11)–(16). The output norm bound uses
  the local radius on the input vector, the operator norm of the linear
  part and the two translation norms. When the Hermitian output has
  the source's trace and purity coordinates, its trace is nonnegative
  and the purity satisfies Mehta's bound. The proof of that bound in
  Lean uses the finite Hermitian spectrum and Cauchy–Schwarz on all
  but a possible strictly negative eigenvalue. The consumer uses
  real coordinate dimensions three and eight for a qutrit output.
- The global reduction from rank-one operators to arbitrary positive
  operators for the particular maps, the trace-norm bound in Eq. (39),
  and the realignment equivalence and examples in §3 remain open.
