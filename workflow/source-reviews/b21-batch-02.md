# B21 batch 2 source obligations

The [batch roster](../batch-roster.json) fixes B21 #9–#16, work identities,
original versions, PDF digests, and reading order. The repository download
command reproduced all eight digests in an empty directory through
`qatlas-cli==0.34.0`. The [source receipt](../source-receipts/batch-02.json)
records the version stamps, acquisition and license links. The appendix
references below concern sections embedded in the fixed PDFs. The
deliverables cite the originals and consist of independently written Lean
definitions and proofs. The PDFs, figures, and supplementary datasets
remain at their providers.

The [leaf-module consumer](../../verification/B21Batch02Consumer.lean)
uses every Paper. Proof dependencies are pinned Qatlib
`5d52b36c7d971c91b333adb9fa74cdfd7024288c` and its Lake dependencies.

## RealWitness24 · 2408.08574v2

- Section III, Lemma 5(ii) and Theorem 8(i), Eqs. (7)–(8), pp. 4–5.
  For arbitrary finite bipartite spaces, a detector is Hermitian,
  nonnegative on the Qatlib separable cone, and negative on its target.
  For Hermitian matrices conjugation equals ordinary transpose. It
  preserves the local positive factors and simultaneously conjugating
  both arguments preserves the trace pairing. Both detection statements
  of Theorem 8(i) and positivity and trace-one normalization of the real
  part follow. The consumer uses a real detector on a 2 × 3 density matrix.
- Section III, Theorem 8(ii). Real detection holds exactly when the
  real part has an ordinary detector. The real part then lies outside
  the separable cone. Existence of a separating witness for every
  nonseparable real part and the local equivalence results of §IV,
  including the NPT construction of Lemma 10, remain open.

## PptApprox09 · 0902.1806v2

- Section III, pp. 6–7 before Eq. (7). Regroup the tensors over all copies
  of the first and second bases. The partial transpose commutes with
  taking the grouped power, and the trace is the scalar power of the
  original trace. For every copy count the tensor power of a positive,
  trace-one PPT matrix is again a positive, trace-one PPT matrix. The
  consumer takes three copies of a 2 × 4 matrix.
- Section I, Theorem 1, and §III, Eqs. (6) onward. The result for every
  positive tolerance at sufficiently large local dimensions also needs
  a PPT entangled seed, trace-distance estimates for the approximating
  separable mixtures, and the finite de Finetti argument. These are
  separate open obligations. No distance limit is used by the Lean result.

## PptMetrology17 · 1709.03995v4

- Quantum Fisher information, Eqs. (2)–(3), p. 2. In the eigenbasis of
  a finite rank-one probe, the only nonzero weights in the double sum
  have exactly one index at the populated eigenvector. Hermiticity
  identifies the two squared amplitudes, giving four times the sum
  over the orthogonal coordinates. For two pure probes and a sum of
  local generators these terms split into the two local Fisher
  informations. In the orthogonal spin-superposition basis, local
  matrix entries off the diagonal equal one half. The consumer evaluates
  Fisher information two for the two-qubit product spin example.
- Tables I–II and the embedded Supplemental Material. Full separable
  benchmarks including mixed-state convexity, numerical PPT states,
  certified Fisher improvement, and noise tolerance remain open.
  Auxiliary numerical matrices are outside the acquisition used for
  these proofs. The v4 links were used for version identification.

## CausalSep20 · 2012.09428v2

- Section II.B–C, Eqs. (2)–(3), pp. 4–5. In the order 00, 01, 10, 11,
  restrict the first-factor partial transpose to the 00/11 and 01/10
  basis pairs. Positivity implies that both determinants are nonnegative.
  The source extends the converse to arbitrary two-qubit states. For the
  ket with coordinates (1, 1, 1, −1)/2, Lean verifies that its projector
  is positive with trace one and both indicated determinants are zero.
  The quadratic form of its partial transpose at (−1, 1, 1, 1) is
  strictly negative. The consumer uses the second minor and failure of PPT.
- Section IV and following examples. The equal-connected families
  and proposed causal criterion in higher dimension were outside this
  finite two-qubit result.

## WitnessEnvelope25 · 2506.23262v3

- Section 3, Theorem 1, Eq. (2), p. 3. For arbitrary paired local basis
  labels, compress the first-factor partial transpose to their paired
  vectors and average with its transpose. The matrix is positive for
  PPT inputs and therefore for every input in the Qatlib separable cone.
  A negative direction certifies entanglement. The consumer chooses
  two labels in spaces of dimensions two and three.
- Section 4, Eqs. (5)–(9). For arbitrary real weights, the quadratic
  score of the symmetrized matrix equals the unsymmetrized trace sum.
  Taking weights as square roots reproduces the weighted score of the
  linear Schmidt-projector witnesses. The stationary envelope analysis,
  optimized examples, and positive-map extension in Theorem 2 remain open.

## SuperWitness16 · 1605.04073v1

- Supplementary Information, Lemma A1(i)–(ii), pp. 5–6. Order states
  by inclusion of their negative-expectation detectors. With a supplied
  detector for the first state, an admissible zero-expectation operator
  has nonpositive expectation on every finer state. With trace-one
  normalization the comparison extends to strictly negative expectations.
  The proof uses nonnegative scaling and the identity as an admissible
  operator.
- Lemma A2, p. 6. Mixing an operator with a separable remainder at a
  weight between zero inclusive and one exclusive leaves the original
  operator finer than the mixture. The consumer uses weight one third
  on a two-qubit system. The alternative remainder condition, necessity,
  the ratio argument, and support-based optimality results remain open.

## PptChannelCost26 · 2603.12130v1

- Section 4.1, Theorem 4.4 and the feasibility hierarchy, pp. 15–16.
  Group input and output registers and transpose both Bob registers.
  For each of the two outcomes, at positive rank the paired Loewner
  inequalities imply positivity of the transposed auxiliary effect.
  Increasing the rank then preserves both inequalities. The same tuple
  satisfies all other constraints including the target trace score.
  The consumer raises rank two to three on an explicit register shape.
- Theorem 4.1, Proposition 4.5, §5 and Appendices A–D. The operational
  equivalence, unconditional existence of a feasible tuple attaining
  the diamond-norm value, dimension-dependent upper bounds, and optimal
  ranks of particular channels remain open.

## ConvexWitness09 · 0910.5413v1

- Section 3.1, Eqs. (3.8)–(3.11), pp. 7–8. Treat each local feasible
  region as the Euclidean unit ball in this optimization. For any
  finite real coefficient map, the relaxed objective has exact
  minimum one minus its operator norm. The compact input ball supplies
  a maximizing vector and a unit vector in the opposite output
  direction attains the minimum. The zero-map case is included.
  Nonnegativity throughout both balls is equivalent to the operator
  norm being at most one. This fixes the choice of sign in the
  optimization. The consumer uses a rectangular coefficient map.
- Section 2 and Appendix A, Eqs. (2.4)–(2.7), provide bounds for the
  local quantum coordinates. Deriving those bounds in the paper's
  specific generator bases, the second optimization of §3.2, and
  the application to the cited state families remain open.
