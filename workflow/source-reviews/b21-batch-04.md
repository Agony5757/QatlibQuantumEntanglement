# B21 batch 4 source obligations

The [roster](../batch-roster.json) fixes B21 #25–#32 in original field
order. The [receipt](../source-receipts/batch-04.json) records each
edition, PDF digest, acquisition and license. Every fixed PDF was
reproduced from an empty cache with the pinned QAtlas client. The
original PDFs and figures remain with their providers.

The [ordinary consumer](../../verification/B21Batch04Consumer.lean)
imports and uses the leaf module of each new Paper. Proof dependencies
use the pinned Qatlib checkout and its locked Lake dependencies.

## LocalOrder24 · 2409.17689v1

- Section II, Definition 1 and Proposition 1. For finite Hermitian
  operators the order on every density expectation is precisely
  Loewner order. Trace-one rank-one tests suffice for the reverse
  direction. If both local pairs are positive and ordered, the
  tensor difference equals the sum of two positive Kronecker
  products. Its trace expectation on every density matrix is
  nonnegative. The bipartite construction therefore cannot meet the
  proposed local order and a strictly negative detection together.
- Section III, Example 1, Eq. (12). Use the printed rational
  coefficients and the tensor square of the projector with
  one-qubit amplitudes (2, 1), normalized by five on each factor.
  Lean checks separability, trace one and expectation exactly
  (-58195359/1677721600). The leaf consumer uses this product-state
  counterexample. It refutes the asserted witness property of the
  printed example. The source's noise and measurement claims,
  Eq. (13), and the multipartite and nonlinear proposals are open.

## DensityShift11 · 1111.5255v1

- Theorem 2, Eqs. (5)–(8). For any Hermitian operator on a nonempty
  finite space, shift by a nonnegative scalar identity to obtain
  a positive matrix with strictly positive trace. Dividing by
  its trace yields a density operator. Subtracting the normalized
  shift gives a positive scaling of the original operator, so
  strict sign detection on any operator is preserved. The consumer
  invokes the representation in dimension six.
- General existence of a witness for a nonseparable state, the
  Choi-map description, and the specific sufficient scalar bounds
  of Theorem 3 are outside the verified result.

## CycleIndex22 · 2208.14596v3

- Section 2, Theorem 2.2 and Eq. (2.11). Evaluate the permutation
  average on two and three copies directly. The swap term is the
  second trace moment. In the three-copy average the three
  transpositions each contribute the product of the first and
  second moments, and the two three-cycles each contribute the
  third moment. The consumer uses the trace-one three-copy formula
  on a three-dimensional reduced state.
- The all-copy cycle partition result, general groups, circuit
  realization and resource bounds in §5, and the asymptotic analysis
  in §3 remain open.

## WitnessSpect07 · 0711.1936v3

- Theorem 1(ii) and Proposition 1. In a finite spectral coordinate
  model, when the positive-eigenvalue coefficients vanish and the
  weighted expectation is nonnegative, every negative-eigenvalue
  coefficient must vanish. For a nonzero eigenvector of a tested
  matrix with negative eigenvalue, the quadratic expectation is
  strictly negative. Its Qatlib Schmidt rank exceeds the tested
  rank. The consumer applies the obstruction at rank two on a
  pair of qutrits.
- The remaining tangent-space restrictions, the projective
  dimension argument, the maximal-negative-subspace bound,
  and classified examples remain open.

## OptimalWit11 · 1109.2300v1

- Section 2, Theorem 2.2. On the finite Choi-matrix side,
  nonnegativity is tested on product vectors. Every nonzero
  positive subtraction contains a nonzero rank-one projector
  with positive residual, by a Gram decomposition.
  Adding the residual preserves product nonnegativity. Checking
  all rank-one subtractions therefore suffices for checking all
  positive subtractions. The consumer uses a (2\times3) matrix model.
- The zero projector changes nothing. The nonzero condition is
  required in the rank-one criterion. The printed Theorem 2.2
  quantifies over any (C), although its proof uses the
  nonzero perturbation property. The full positive-map/Choi
  bridge and the specific maps in Theorem 3.2 remain open.

## PptMoments25 · 2503.17525v1

- Lemma 3, Eq. (13). All elementary symmetric polynomials of
  the real finite spectrum are nonnegative exactly when the
  Hermitian operator is positive semidefinite. If a negative
  eigenvalue existed, the reflected characteristic polynomial
  would vanish at a positive argument, although its expansion has
  nonnegative terms and a strictly positive leading term.
  Zero eigenvalues are included.
- Eq. (14). Trace powers are the corresponding spectral moments.
  Applying Mathlib's Newton identities gives the antidiagonal
  recurrence. The leaf consumer applies the exact positivity
  equivalence to the partial transpose of a (2\times3) input.
  The arbitrary partition closed form, circuit for measuring
  moments, and resource and statistical estimates remain open.

## SymMeasure25 · 2512.10380v1

- Section 3, Eqs. (16)–(19) and Theorem 1. The repeated rows and
  columns are obtained by augmenting each local effect family
  with copies of a scalar identity. For a product state the
  matrix factors as an outer product, and the Euclidean
  lengths give its rectangular trace norm. Together with the
  triangle inequality this proves the bound on Qatlib finite
  separable mixtures whenever the two local second-moment
  estimates are supplied. The consumer uses unequal local
  dimensions and two appended rows and columns.
- Deriving Eq. (19) from the paper's specific symmetric POVM
  normalization and checking the concrete examples and
  multipartite extension remain open. The rectangular norm
  lemmas are shared with TwoQubitPpt09, whose existing public
  theorem types and names remain available.

## ChoiExtremal11 · 1106.4279v1

- Section III, Eq. (8). Rescaling the first set of coordinates
  preserves biquadratic form coefficients and pointwise
  nonnegativity. Nonzero scales give an inverse action. A
  decomposition into two nonnegative biquadratic forms is
  transported back to the original form, so extremality is
  preserved and reflected. The consumer rescales all three
  coordinates by two.
- Explicit construction of the corresponding matrices in
  Eq. (9), the map-to-form extremality bridge, and the PPT
  examples with the comparative detection thresholds remain open.
