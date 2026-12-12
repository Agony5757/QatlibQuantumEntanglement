# B21 batch 13 source review

This batch covers B21 works 97–103. The [portable roster](../batch-roster.json) and
[source receipts](../source-receipts/batch-13.json) identify all versioned PDFs, SHA-256
digests and reading references. The [ordinary consumer](../../verification/B21Batch13Consumer.lean)
applies results imported directly from all seven paper modules.

| Work | Fixed source and model | Verified result |
| --- | --- | --- |
| QutritInert22 | 2204.09252v1, Theorems 16–17 and the pure Schmidt model. | Partial transpose acts as a coefficient-weighted swap. The equal-index vectors have squared eigenvalues, and the symmetric and antisymmetric pairs have opposite product eigenvalues. With three positive coefficients, the three antisymmetric pairs give independent negative eigenvectors. |
| SpaDecomp13 | 1309.2883v2, Proposition 1 and Eqs. (5)–(7), for the qutrit Bell-phase family. | The scaled Bell mixture is positive and its partial transpose is nonnegative on products. The selected principal minor has determinant (-((1-gamma)^3/4+gamma^3)), ruling out positivity in the source interval. The partial transpose of the uniform structural approximation is positive. |
| GaussGme24 | 2412.09757v3, Lemma 1 and Eqs. (13), (19)–(20), grouping positions and momenta. | Vanishing trace pairing forces the positive factors' product to vanish, and a nonzero complementary factor produces a zero eigenvalue. A reflection of the transposed physical covariance matrix and convex averaging prove that discarding cross covariances preserves positivity. |
| PptBell99 | quant-ph/9910063v1, Eqs. (13)–(15), with finite bipartite Hermitian involutions and CHSH at classical bound two. | The squares on the two PPT slices cancel their commutator terms. A variance bound on each positive trace-one slice then gives the absolute CHSH bound. |
| MultiSep14 | 1402.4428v1, Theorems 1–2 and Eqs. (3)–(7), (16)–(17), with finite real coefficient arrays. | Singular operator norm bounds the exact product pairing and every normalized mixture under local Euclidean radii. The squared coefficient length of a product tensor factors over all local sites. |
| SmallWitness25 | 2506.09298v4, Eqs. (4)–(8) and Propositions 3.1–3.2, on finite complex matrix blocks. | The projected contraction exactly represents the product quadratic form. For Hermitian qubit operators, trace and determinant characterize positivity. The projected trace over all qubit directions is decided by the source's partial-trace quantities. |
| OptimalData21 | 2101.02038v3, Eqs. (2)–(3) and the gradient and Hessian discussion, for a finite Gibbs support. | The derivatives of the raw moments yield the Gibbs mean and directional variance. Cauchy–Schwarz makes the second derivative nonnegative, so the finite inference cost is convex along the coupling line. |

## Remaining source obligations

- QutritInert22 retains the classification of mixed states and the upper and lower
  inertia possibilities for general two-qutrit witnesses.
- SpaDecomp13 retains the spanning proof of optimality, the precise spectral
  approximation cutoff and the realignment entanglement certificate at that cutoff.
- GaussGme24 retains the separability SDP, strong-duality and optimality conditions,
  the full symplectic models and numerical computations.
- PptBell99 retains other Mermin scenarios, arbitrary partitions and the
  extension from involutions to general dichotomic observables.
- MultiSep14 retains the full state-to-Bloch conversion with dimension constants,
  arbitrary experimental bases and the original multipartite witness comparison.
- SmallWitness25 retains the unique negative eigenvalue characterization and the
  quartic decision procedure and qutrit generalization.
- OptimalData21 retains gradient-iteration convergence, actual optimal witness
  construction, Monte Carlo and the claimed scaling and data efficiency.

The next batch starts field B23 after all 103 B21 works have been recorded.
