# B26 batch 50 · source and proof review

Baseline: `7a5f4a84a48f660219a69b7d7cfdf8cf92c27706`.
Lean evidence: `ae810dac46f278b68eb5a555b970b3c18db1d28f`.
Eight original research papers, 101 fixed-source pages, 35 claims and 81 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence evidence and SHA-256 of every PDF. The arXiv API returned no licence URL for these eight records and no licence statement was detected in the fixed PDF text; this is recorded without inferring a default licence. Repeater98 c001 was re-frozen after the fixed PDF image confirmed the square root in `p2=sqrt(9/10)` and the exact `(1-p2²)/(8p2²)` term in Eq. (9). The earlier extraction log is retained separately.

## Confirmed finding

TwoStepHyper21 e001 affects c003 and is classified as a typo. Eq. (29) prints the F2n numerator with the opposite sign. Combining the preceding equations gives `10pp ps-pp-ps+1+pt(5-5pp-5ps-4pp ps)`. At `pp=3/5, ps=4/5, pt=1`, the printed numerator is `-12/25` and the denominator is `1402/125`, so the printed coefficient is negative. `secondPhase_eq_neg_printed` and `secondPhasePrinted_negative_example` verify the finding. `second_weights_normalized` independently proves the corrected normalization. The printed and corrected expressions are separate declarations; finding evidence is excluded from positive coverage.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| TwoStepHyper21 | C | C | C | C | D | c001, c002, c004, c005 C; original c003 D; e001 confirmed |
| NonGaussCV10 | C | N/A | C | C | C | c001–c004 C |
| Gaussifier13 | C | C | C | C | C | c001–c005 C |
| FastPurSim23 | C | C | C | C | C | c001–c004 C |
| MbqcPur17 | C | C | C | C | C | c001–c004 C |
| MbDistill25 | C | C | C | C | C | c001–c004 C |
| Repeater98 | C | C | C | C | D | c001–c004 C; c005 open |
| TwistedBE13 | C | N/A | C | C | D | c001, c003, c004 C; c002 open |

The 43 paper/claim reports give 37 passing and 6 open results, with 32 individual C claims. NonGaussCV10, Gaussifier13, FastPurSim23, MbqcPur17 and MbDistill25 are C at paper level. The other three retain one D claim each. The independent TwoStepHyper21 e001 finding report also passes. No open claim is counted as a proof delivery.

## Checked mathematical boundaries

- TwoStepHyper21: finite first/second-stage weights, conditional gain, efficiency positivity and failure weights. The Eq. (29) sign error and corrected normalization are proved. Full optical protocols, threshold regions and reuse dynamics remain open.
- NonGaussCV10: odd/even scalar orders, sign-form gain certificates and reported accounting. Beam-splitter operators, Wigner tomography and finite-statistics reconstruction remain open.
- Gaussifier13: pumping weights, binary depth, zero/moment propagation and trace-ratio signs. Characteristic-function equivalence and all local-uniform, moment and fidelity convergence results remain open.
- FastPurSim23: exact diagonal bit counts and B2 enumeration. Constant-time gate semantics, larger graph-state representations, genetic optimization and full-stack logical-teleportation comparisons remain open.
- MbqcPur17: printed thresholds and scalar fixed-point/localization certificates. Operator recurrences, encoded communication, full noise localization and graph-state numerics remain open.
- MbDistill25: Pauli-frame cancellation, depolarizing composition and exact input-Bell quadratic with minimum 1/4, plus error-budget signs. Arbitrary stabilizer recovery, protocol distinctions, HGP asymptotics and numerical thresholds remain open.
- Repeater98: the Eq. (9) map, selected fixpoints, the Eq. (12) threshold radicand, finite connection and resource recurrences. General Fmin/Fmax analysis, convergence, temporal-resource formulas and simulations remain open.
- TwistedBE13: complete-MUB scalar bound, exact real correlation values and d=3 setting counts without truncated natural subtraction. General MUB separability, magic-simplex/PPT parameterization, tomography and multipartite generalization remain open.

Local verification: `LINT_OK modules=487`, root build 4563 jobs and `AXIOM_AUDIT_OK modules=488 declarations=6683`.
Compiled registry: 2157 theorem declarations, exactly 81 new theorem links; each new declaration was checked against its module and FQN before scoring.
