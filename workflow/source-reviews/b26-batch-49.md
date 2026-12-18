# B26 batch 49 · source and proof review

Baseline: `f6d0ca1442e3d2345bc663b4febddcb51df07ef6`.
Lean evidence: `671469a1e202657fa58233c743f4f276ff268048`.
Eight original research papers, 75 fixed-source pages, 37 claims and 84 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence evidence and SHA-256 of every PDF. The arXiv API returned no licence URL for these eight records and no licence statement was detected in the fixed PDF text; this is recorded without inferring a default licence. BoundDecoh07 Eq. (17) was recomputed from its circulant 3×3 block and three 2×2 blocks. RainsNonad17's positivity endpoints were checked against the page image. No confirmed erratum was added.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| MarkovGap25 | C | C | N/A | C | D | c002–c007 C; c001 open |
| CvMixed10 | C | N/A | C | C | C | c001–c005 C |
| OneStepPur21 | C | N/A | C | C | C | c001–c004 C |
| BoundDecoh07 | C | C | C | C | D | c002–c005 C; c001 open |
| RainsNonad17 | C | C | N/A | C | C | c001–c004 C |
| LongRange25 | C | C | C | C | C | c001–c003 C |
| SwitchDist23 | C | C | C | C | D | c001–c003 C; c004 open |
| LocalGauss11 | C | N/A | C | C | D | c001, c003–c005 C; c002 open |

The 45 paper/claim reports give 37 passing and 8 open results. There are 33 individual C claims. CvMixed10, OneStepPur21, RainsNonad17 and LongRange25 are C at paper level because every claim has restricted support. The other four papers retain one D claim each. No open claim is counted as a proof delivery.

## Checked mathematical boundaries

- MarkovGap25: SOTS entropy and monogamy identities, threshold arithmetic and concentration positivity. SOTS distillability, logarithmic-negativity concavity and all Haar probability arguments remain open.
- CvMixed10: finite trace/covariance sums, success normalization and reported numerical comparisons. Wigner integration, full entanglement monotones, Gaussification and optical measurements remain open.
- OneStepPur21: all four ideal Bell labels, noise coefficients, duty cycles, ideal efficiency ratios and printed fidelity comparisons. Optical operators, tomography and experimental uncertainty remain open.
- BoundDecoh07: zero negativity for `3<a≤4`, the a=4 witness formula/endpoints and spin-factor bounds. Full block-norm derivations, lifetimes, revivals, UPB and temperature simulations remain open.
- RainsNonad17: trace arithmetic, the exact `0.0100691` printed gap, logarithmic additivity and the support-eigenvalue inequality for `α≤1/5`. CSS/REE derivations, SDP feasibility/duality and operational rates remain open.
- LongRange25: finite monogamy, exponent signs and coefficient positivity. Infinite-sum integrability, quantum rainbow states, rotationally invariant constructions and free-fermion numerics remain open.
- SwitchDist23: exact swap/distill formulas, strict equal-fidelity gain for `1/2<F<1`, and threshold rewards. Aging, age discretization, policy iteration and all simulation metrics remain open.
- LocalGauss11: rotation/squeezing determinants, loss interpolation, Wigner normalization endpoints and reported numerical comparisons. Fock derivatives, full covariance optimization and physical enhancement proofs remain open.

Local verification: `LINT_OK modules=479`, root build 4555 jobs and `AXIOM_AUDIT_OK modules=480 declarations=6502`.
Remote leaf verification: `f71189f2ec524020b395eb183a5a9cd7`, SwitchDist23 at the same Lean commit, `AXIOM_AUDIT_OK modules=1 declarations=40`.
