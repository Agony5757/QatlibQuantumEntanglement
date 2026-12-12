# B21 batch 12 source review

The batch covers B21 works 89–96. The [portable roster](../batch-roster.json) records
each versioned source, digest and reading locator. The [source receipts](../source-receipts/batch-12.json)
record the fixed arXiv downloads. The [ordinary consumer](../../verification/B21Batch12Consumer.lean)
imports every paper leaf and applies a compiled result.

| Work | Fixed source and mathematical model | Verified results |
| --- | --- | --- |
| NptSubspace13 | 1305.0257v2, Theorem 1 and the anti-diagonal construction on finite complex bipartite spaces. | The anti-diagonal sum map is surjective onto all nonempty levels, so its kernel has dimension ((m-1)(n-1)). A nonzero PSD matrix supported in the kernel has a nonzero coupling on the first occupied anti-diagonal. Under partial transpose that coupling reaches a vanishing diagonal, excluding positivity. |
| WitnessInert20 | 2007.13041v2, Lemma 4 and Theorem 6 on partial transposes of states and witness inertias. | The partial transpose of a pure two-qubit Schmidt state is explicitly diagonalized. Its characteristic roots counted with multiplicity are (s^2,st,-st,t^2), giving the source's inertia on entangled pure inputs. |
| EquiFrame24 | 2411.07065v4, Eqs. (7), (9)–(13), and (19)–(22) on finite conical designs. | Trace pairing with the flip gives the exact coincidence/purity identity from the moment operator. The per-block centered variation is nonnegative, and the comparison for partial sums follows with the source's common scaling. |
| WernerSos10 | 1007.1830v1, the Werner state discussion preceding §II and the rank-two model in §II. | The partial transpose is the Werner numerator with the unnormalized maximally entangled projector. Its expectation is nonnegative for the normalized two-term Schmidt data at (alphaleq 1/2). The maximally entangled vector detects failure of positivity when (dalpha>1). |
| CollPurity23 | 2312.04957v1, §II Eqs. (2)–(3), with the fixed two-qubit Bell projector and local depolarizing maps. | The noisy family's trace-square feature is (1-3p/2+3p^2/4). Applying both local depolarizers gives the effective operator with visibility ((1-p)^2) and white weight (p(2-p)). |
| BellDiag05 | quant-ph/0507035v2, Eqs. (4-22)–(4-28) and the §4 simplex cases restricted to two qubits. | The two GHZ-sign probabilities of each normalized product lie in ([0,1/2]). Concrete normalized products attain the relevant corners, giving the exact objective minima (x/2) and ((1-x)/4) on the two source intervals. |
| ChoiFamily11 | 1107.2720v1, Eqs. (1)–(2) and Theorem 1's product vectors in the qutrit witness model. | The positive boundary parameter obeys both printed linear identities. The uniform product and the fourth listed product vector have exact zero expectation for the normalized source witness on their stated parameter domains. |
| LightLevels26 | 2602.08180v1, Eq. (10) and supplemental Eqs. (27)–(32) in finite product observables. | Two-site variances add on normalized products. The local completeness and squared-expectation constraints give the dimension-minus-one floor. Weighted variance concavity extends the two-site bound to finite separable mixtures. |

## Remaining source obligations

- Johnston's global upper bound uses the maximum size of an entangled subspace.
  The dual-cone construction attaining the maximum negative-eigenvalue count in
  Theorem 2 remains open.
- The witness inertia classification across mixed states, all two-qubit witnesses,
  higher local dimensions and X-state families remains open.
- The general tight-frame construction of the conical moment operator, the
  positive-map applications and the other correlation criteria remain open.
- The converse Schmidt-rank-two threshold construction, the quartic non-SOS
  certificate and the multiple-copy undistillability question remain open.
- The noisy measurement response for arbitrary input channels, all three
  applied witness models and the empirical classification and cost comparisons remain open.
- The larger multi-qubit and qutrit feasible regions, their optimization,
  decomposability and detection examples remain open.
- The remaining six nonuniform qutrit products, their spanning matrix, the
  partial-conjugate spans and the general optimality and indecomposability remain open.
- The derivation of the optical operators for multilevel emitters, the
  many-site bound, the other inequality, the numerical noise models and measured
  robustness remain open.
