# B26 batch 47 · source and proof review

Baseline: `2a7849f80400c297096d0d987e2fc775c244fcf9`.
Lean evidence: `c01d9732fc4a8fa63711793f9e0628e03467d5f1`.
Eight original research papers, 287 fixed-source pages, 44 claims and 69 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence and SHA-256 of every PDF. The 178-page AssistPur11 thesis was scoped across multiparty state transfer, one-shot costs and assisted distillation, not only its auxiliary measurement introduction. PeresBound14 was checked with raw text and page images; Eq. (8) is exactly `(-3386+18√42-5√131+45√5502)/43025`.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| AssistPur11 | C | C | C | C | D | c003, c006, c008 C; c001, c002, c004, c005, c007 open |
| BasicNoise25 | C | N/A | C | C | D | c001–c003 C; c004, c005 open |
| CrossKerr08 | C | N/A | C | C | D | c002, c003 C; c001, c004 open |
| PeresBound14 | C | N/A | C | C | C | c001–c004 C |
| IndistPur23 | C | N/A | C | C | D | c002–c004 C; c001, c005 open |
| BellDiag22 | C | C | N/A | C | D | c001, c002, c004, c005 C; c003 open |
| GeneralPur16 | C | C | C | C | D | c001, c002, c004, c005 C; c003 open |
| ErrorCount20 | C | C | C | C | D | c003, c004 C; c001, c002, c005–c008 open |

The 52 paper/claim reports give 26 passing and 26 open results. D preserves the original obligation and is not counted as a proof delivery. PeresBound14 is C because every claim has restricted support; its matrix partial transpose, POVM probability derivation, local-polytope argument, robustness and numerical SDP/min-entropy proofs remain open.

## Checked mathematical boundaries

- AssistPur11: logarithmic product costs, lossless blocking and max/min rate bookkeeping. Decoupling, typicality, one-shot protocols, assisted-rate equivalence and fault tolerance remain open.
- BasicNoise25: Eqs. (1)–(6), (10)–(14), including the strict parameter ranges. The global-noise insertion was cross-checked against Figs. 3 and 11; the suspected denominator mismatch was resolved and is not an erratum. Device models and experiments remain open.
- CrossKerr08: primary and ideal fidelity formulas, equal-phase weights and the exact two-to-one yield ratio. Optical QND semantics and QND3/QND4 remain open.
- PeresBound14: normalized spectrum, vector norm identities and positivity of the exact Bell expression using rational square-root bounds. Printed SDP/randomness values are recorded only as reported values, not independently generated numerical certificates.
- IndistPur23: bosonic singlet bound and zero case, Werner success/fidelity and thermal endpoints. General output coefficients, fermions, concurrence and constrained optimization remain open.
- BellDiag22: coordinate-permutation and uniform normalization plus arithmetic in Tables 1–2. Sampling, separability/entanglement criteria and visual geometric conclusions are not proved by these table identities.
- GeneralPur16: normalized X diagonal, the two output-order inequalities and both finite examples, including success c²/2. General convergence, coherence conditions and fixed-point stability remain open.
- ErrorCount20: actual nonnegative finite-ensemble proofs of `Fg≤F≤1-(1-Fg)/m`, modular counter and position syndromes, opposite-error ambiguity and phase involution. Full purification semantics, resource/yield asymptotics, noisy auxiliaries, GHZ and the ebit lower bound remain open.

Local verification: `LINT_OK modules=463`, root build 4538 jobs and `AXIOM_AUDIT_OK modules=464 declarations=6070`.
Remote leaf verification: `e720ab414c64449aa56cd971bdcd0826`, ErrorCount20 at the same Lean commit, `AXIOM_AUDIT_OK modules=1 declarations=58`.
