# B22 batch 55 · source and proof review

Baseline: `2d1941d23859fac239f698db13080fca5db6b3d0`.
Lean evidence: `8d67e15f958924317757c174dfbda71ea471782d`.
Eight original research papers, 95 fixed-source pages, 52 claims and 123 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence evidence and SHA-256 of every PDF. The arXiv API returned no licence URL for these eight records and no licence statement was detected in the fixed PDF text; this is recorded without inferring a default licence. Version stamps are recorded individually, including the four PDFs without a detected stamp. Six source findings are recorded independently (four typos and two boundary issues); none is counted as positive proof coverage.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| EntPolytopes17 | C | C | N/A | C | D | c001, c002, c004, c005 C; c003 D (open) |
| TeleportGme22 | C | N/A | C | C | C | c001–c008 C |
| GeomConc22 | C | C | D | C | D | c001, c003, c004 C; c002, c005 D (open) |
| AccessGme20 | C | N/A | N/A | C | D | c001, c002, c004–c007, c009 C; c003, c008 D (open) |
| RandomGme20 | C | C | C | C | D | c001, c004–c006 C; c002, c003 D (open) |
| SloccSemi07 | C | N/A | N/A | C | D | c004, c005 A; c001, c006–c008 C; c002, c003 D (open) |
| NeutronGme13 | C | N/A | C | C | C | c001–c004 C |
| MarkovGhzW25 | C | C | N/A | C | C | c001–c007 C |

All 66 reports were produced: 52 pass (three whole-paper C results, two individual A claims, 41 individual C claims and six finding reports) and 14 record open scope (nine D claims and the five papers that contain them). D claims are preserved as open obligations and are not counted as proof delivery. The weak-measurement GHZ formula is proved exactly, but its Claim remains C because projectivity of the measurement operators at `lambda=1` is not separately compiled. No numerical fit or experimental readout is counted as a general theorem.

## Checked mathematical boundaries

- EntPolytopes17: qubit entropy, critical-norm monotonicity, simplex rescaling, gamma rate/mean and RMS scale, and the equivalence between `delta_L(p)≤1/(2 sqrt L)` and `p≥1−L^(−3/2)+1/(2L^3)` for `L≥1,p≥1/2`. The Gaussian measure-theoretic derivation, Bernoulli limit and weak-overlap geometry remain open; the source itself defers the rigorous Bernoulli proof.
- TeleportGme22: exact fidelity identities, baseline square-root criterion, two-outcome POVM factor bound, canonical Schmidt zero dichotomy, Lemma 11 purity defect and fixed-party logic. Full LOCC operator proofs, convex-roof GME properties and the exhaustive four-qubit analysis remain open.
- GeomConc22: general reduced W purity to concurrence algebra, GBC zero/positive/AME properties and exact three/four-qubit GHZ/W comparisons. General finite products, Mahler monotonicity, asymptotic ratio and ordering families remain open.
- AccessGme20: scalar endpoint formulas, clipped-ensemble repair, fidelity monotonicity and table evaluation. Finding e001 (typo): the clipped average is not generally equal to the raw cutoff; a two-point example gives `1` versus `5/4`, and the final step must be an inequality plus monotonicity. Finding e002 (boundary): Table I uses `m0=2^(N/2)` although the chosen N-GHZ state has Schmidt rank two; the six-photon values are `0.0794` versus `0.420`, so the table needs a relaxed-rank declaration. Finding e003 (boundary): the second formation branch is `0/0` at `m=2,D=2`; the first branch must be used. Full operator-level convex-roof bounds and witness optimality remain open.
- RandomGme20: gate counts, IPR endpoints and exact two-outcome weak-measurement GHZ Schmidt probabilities for arbitrary N. Random-unitary/Clifford growth, MPS fits and random-state weak-measurement fits remain open.
- SloccSemi07: general `IV`, restricted `F9/F10` and all three restricted `D` laws are proved on all 16 coefficients. Finding e001 (typo): Lemma 1's printed GHZ amplitudes `1/2` have norm-squared `1/2` and give `F9=1/16`; normalized amplitudes `1/sqrt2` give the claimed `1/4`. The `F1–F8` laws, 28-class classification and general n-qubit combinatorics remain open.
- NeutronGme13: effective-state normalization, RF weight splitting, absorber renormalization, contrast algebra and exact witness intervals. The asymmetric noisy GME interval ends at zero and is not a positive detection. Full RF dynamics, inherited witness criteria and experimental uncertainty remain outside coverage.
- MarkovGhzW25: covariance determinant and special points, initial values, exact dephasing preservation at S/Q and superposition endpoints. Finding e001 (typo): Eq. (14) gives `p=0` W and `p=1` GHZ, contrary to the later dominance prose; `p=.75` is GHZ-dominated, and the Conclusion also reverses the S/Q protection regimes. Finding e002 (typo): P has AB/AC uncorrelated and BC anticorrelated, while R has AB/AC anticorrelated and BC correlated, contrary to the pair descriptions. Amplitude-noise ESD, residual asymptotics and superposition phase diagrams remain open.

Local verification: `LINT_OK modules=526`, root build 4603 jobs and `AXIOM_AUDIT_OK modules=527 declarations=7983`.
Compiled registry: 2838 declarations in this repository's modules, 2715 retained and exactly 123 new theorem links.
Independent Metadata verification: `METADATA_V4_OK papers=439 reader_files=441` and `DOMAIN_WORK_IDENTITIES_OK works=434 implementations=434`.
Remote leaf verification at the same Lean sources and Qatlib revision `dc8bf6278624882c16509346f20c2dc76ffb0e6e`: EntPolytopes17 `16f975e96ced49f2905c4e0874bd3678` (23 declarations), TeleportGme22 `6ede313e9f9e4911a6edd02bd11d62cd` (26), GeomConc22 `6501682e46214ae7876875d24c24f6dc` (28), AccessGme20 `944ad3e7586243999afc04308707c5b4` (25), RandomGme20 `2626ac75fce941bfb2bd1da1dbb2bf0b` (25), SloccSemi07 `5db0f9328b6745f9b24fad6572698fed` (90 across two modules), NeutronGme13 `014781474fdc4230b0bbb01033d59191` (28) and MarkovGhzW25 `3177538b47724768b56cd29b2616e9b5` (30). Every job reports `AXIOM_AUDIT_OK` and exit code zero. The Neutron/Markov worktree receipts use the subsequent metadata-only commit `aa0ad41ac05df6f3a1b5d4a26044a7ea016aba96`; their Lean file inputs are unchanged. One Markov container-creation timeout was retained in the external check log and the fresh retry passed.
