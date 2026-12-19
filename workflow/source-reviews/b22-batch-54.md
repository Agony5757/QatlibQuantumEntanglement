# B22 batch 54 · source and proof review

Baseline: `64c2d2040cf2f2ec7a0cb14194fed6335318d692`.
Lean evidence: `0f295a67e0b283a35e1d73a8af5fb3ba4aceb78c`.
Eight original research papers, 136 fixed-source pages, 56 claims and 120 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence evidence and SHA-256 of every PDF. The arXiv API returned no licence URL for these eight records and no licence statement was detected in the fixed PDF text; this is recorded without inferring a default licence. All eight arXiv version stamps were detected in the fixed PDF text and all eight identities are registry-verified. Five source findings are recorded as errata across three papers (three counterexamples and two typos); none is counted as positive proof coverage. The D2 shear computation is supplemental evidence against an overgeneralized reading, not a source erratum.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| GmeSurvival21 | C | C | N/A | C | D | c001–c005, c007 C; c006 D (open) |
| SloccNine07 | C | N/A | N/A | D | D | c001 A; c003, c006 C; c002, c004, c005, c007 D (open/refuted) |
| DipoleGhzW16 | C | N/A | D | D | D | c001–c003 C; c004–c008 D (open/refuted) |
| SeqDetectGme22 | C | C | N/A | C | D | c001–c005, c007 C; c006 D (open) |
| NnCertGme22 | C | N/A | N/A | C | D | c003, c005 C; c001, c002, c004, c006, c007 D (open) |
| CqedEcsGhzW14 | C | N/A | C | C | D | c002–c004 C; c001, c005 D (open) |
| DiCertGme21 | C | N/A | C | C | D | c002 A; c003–c006 C; c001, c007 D (open) |
| SymGaussGme08 | C | N/A | N/A | C | D | c003, c004, c007 C; c001, c002, c005, c006, c008 D (open/refuted) |

All 69 reports were produced: 36 pass (two individual A claims, 29 individual C claims and five finding reports) and 33 record open scope (25 D claims and the eight papers that contain them). D claims are preserved as open obligations and are not counted as proof delivery. These grades certify finite supporting results, not full original theorems except where a Claim is explicitly marked A. No unverified numerical result is counted as a proof.

## Checked mathematical boundaries

- GmeSurvival21: Table I witness signs and numerical bounds, the quadratic root behind Proposition 3, the `d=2` specialisations, scalar tree inequalities, crossing-pair count, average-fidelity algebra and the nonempty interval of Theorem 3. Claim c006 (cycle biseparability) remains open, as do the operator-level decompositions, distillation and genuine-nonlocality statements.
- SloccNine07: the general quadratic relative invariant (2.4) under arbitrary local `2×2` operators and the listed `G_abcd` values are proved on all 16 coefficients; B1.1 is checked by an explicit diagonal identity. Finding e001 (typo): (2.5) is minus (2.4). Finding e002 (counterexample, repaired separately): the printed A1.2 operators do not map to `φ₄` up to scalar; `diag(1,i)⊗I⊗diag(1,i)⊗I` gives `(1+i)φ₄`. Supplemental D2 computation: `D₂=2` becomes `6` or `−2` under det-1 shears, rejecting an overgeneralized unified scaling law but not the restricted semi-invariant transformations in the source; this is not recorded as an erratum. The 49-class classification and the other family equivalences remain open.
- DipoleGhzW16: scalar line and loop intensity expressions and quoted extrema are compiled. Finding e001 (counterexample, unrepaired): on the full eight-dimensional three-qubit basis, every two-excitation state satisfies `E⁺E⁺|ψ⟩=0`; the numerator of (11) vanishes, while the printed numerators of (12), (13), (23) equal `4(I−1)`. The reported nonzero `g²` values and nonclassicality conclusions therefore do not follow. The full intensity operator sum and optical probing claims remain open.
- SeqDetectGme22: the `2×2` Lüders-root square and coefficients, scalar attenuation/recycling recurrences, witness expansion, threshold brackets and finite even-binomial checks. Eq. (17) is transcribed with its printed left side `λ_k²`; this corrects the extraction text, not the paper. The general Vandermonde sum, full operator recursion, mixed-state sequence and unbounded-detection limit remain open; c006 is open.
- NnCertGme22: exact GHZ–Werner threshold algebra `2^(n−1)/(2^n−1)` and the `4/7`, `8/15` values. Supplemental Cauchy–Schwarz proofs give real-product GHZ/W overlap bounds `1/2`, `2/3` with maximizers. The density-matrix criterion, sampling construction, neural-network accuracies, empirical thresholds and robustness experiments remain open.
- CqedEcsGhzW14: coherent-overlap positivity, qubit-encoding normalization, real-product GHZ/W overlap bounds and scalar witness/photon-number evaluations. Complex-phase reduction, all bipartitions and mixtures, cavity dynamics and decoherence simulations remain open; c001 and c005 are open.
- DiCertGme21: the minimal/full covering formulas and their order are proved generally (c002 A). The `N=3` saturation, scalar min-cut ratio and covering optimality, convex GME-weight bound and exact CHSH numerical evaluations are also compiled. Graph-theoretic mincut and handshake proofs, experimental uncertainty, post-selection and the general decomposition theory remain open; c001 and c007 are open.
- SymGaussGme08: reduced determinant and concavity, expanded GLEMS discriminant, exact one-sided limits and the constant `c₂` tail. Finding e001 (typo): at `N=2,b>1` the printed plus sign in `z₂` gives `ν_min=b−√(b²−1)<1`; the minus sign gives determinant one. Finding e002 (counterexample, unrepaired): at `a²=7/4,b²=5/4,c₁²=13/8`, the first branch tends to `16/25` and the middle branch to `35/32`; the first denominator also vanishes at `c=1` for `a≠b`. General symplectic diagonalization, localization, residual-contangle optimization and molecular scaling remain open.

Local verification: `LINT_OK modules=518`, root build 4595 jobs and `AXIOM_AUDIT_OK modules=519 declarations=7769`.
Compiled registry: 2715 declarations in this repository's modules, 2595 retained and exactly 120 new theorem links.
Remote leaf verification at the same Lean commit and Qatlib revision `dc8bf6278624882c16509346f20c2dc76ffb0e6e`: GmeSurvival21 `6514376ff27d404d9d177b9f292ef5bb` (60 declarations), SloccNine07 `da1c1f2493a64f64acb0f259bd036c95` (61), DipoleGhzW16 `ba5c0ca4e7af48b193ba4a68aee9bd26` (33), SeqDetectGme22 `4c92cf3570de4e12ba0c4e22a9dce604` (40), NnCertGme22 `607d69c011144b48b978c80c7dda653c` (15), CqedEcsGhzW14 `0369f3b96ee24a098a8f915b73b54abd` (23), DiCertGme21 `4f2b80b6ca0849239f4b4144ac8f96c5` (21) and SymGaussGme08 `cd6a6e5b1f094365a1c96601a188b0cd` (36). Every job reports `AXIOM_AUDIT_OK modules=1` and exit code zero.
