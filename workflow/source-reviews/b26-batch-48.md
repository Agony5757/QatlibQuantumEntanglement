# B26 batch 48 · source and proof review

Baseline: `de98dc8041907ae36d959c16051bee885d90d1ec`.
Lean evidence: `a1b1f464f2a6998f54b858d95e223377ec7a3c57`.
Eight original research papers, 137 fixed-source pages, 33 claims and 61 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence and SHA-256 of every PDF. MatrixDist19 Eqs. (16)–(19) were recomputed including both squared contributions from the first row of A and the two nonzero entries of B. The resulting normalization and leading-pair identities agree with the paper; the earlier suspected defect was a calculation omission and is not recorded as an erratum.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| MatrixDist19 | C | N/A | N/A | D | D | c002, c003 C; c001, c004 open |
| NeutralDist25 | C | C | C | C | D | c001–c004 C; c005 open |
| InterpPur25 | C | C | C | C | D | c001, c002 C; c003, c004 open |
| BoundNonloc20 | C | N/A | C | C | D | c002, c003 C; c001, c004 open |
| NoiseGuess23 | C | C | C | C | D | c001–c004 C; c005 open |
| DoublePur08 | C | N/A | C | C | C | c001–c003 C |
| BlindDist13 | C | C | C | C | D | c001, c003, c004 C; c002 open |
| CatalystNo23 | C | C | C | C | D | c001–c003 C; c004 open |

The 41 paper/claim reports give 24 passing and 17 open results. D preserves the original obligation and is not counted as a proof delivery. DoublePur08 is C because every claim has restricted support; its optical implementation and wavelength-conversion efficiency remain open. No confirmed erratum was added in this batch.

## Checked mathematical boundaries

- MatrixDist19: trace, squared-norm and leading-diagonal identities for Eqs. (16)–(19). The general matrix inequality, full singular-value ordering and optimization arguments remain open.
- NeutralDist25: finite round/rate accounting, Hartley-support restriction and small Pauli-count identities. Entropy bounds, purified distance, discrete optimality and the neutral-atom implementation remain open.
- InterpPur25: two-protocol weights, fixed rate/fidelity formulas and scaling. The asymptotic protocol, pairwise global optimality, DEJMPS recurrence, REE comparison and finite-N output bounds remain open.
- BoundNonloc20: diagonal normalization, printed Śliwa violation and filter/direction scalar checks. POVM locality, partial transposes, biseparability and numerical SDP evidence remain open.
- NoiseGuess23: exact Pauli probabilities and weight ordering for `p<3/4`, finite weight/decoding endpoints and auxiliary overhead. Random-code performance, full fidelity, nondegenerate-code Hamming asymptotics and numerical experiments remain open.
- DoublePur08: finite port labels, normalized corrected ensemble, Eq. (11) and strict gain for `1/8<F<1`. The ideal first-stage resource statement is compiled; optical operators and physical wavelength conversion remain open.
- BlindDist13: finite angle/pad bijections, hashing counts and Werner normalization using the paper's `wernerGood F = F`. Asymptotic hashing, the entropy threshold, no-signalling security and composable privacy remain open.
- CatalystNo23: scalar zero/positivity, normalization and catalyst-cancellation consequences. Relative entropy, PPT operations, operational rates and the coherence extension remain open.

Local verification: `LINT_OK modules=471`, root build 4547 jobs and `AXIOM_AUDIT_OK modules=472 declarations=6297`.
Remote leaf verification: `f1ff1fde3e35431baee27dee903d66ec`, NoiseGuess23 at the same Lean commit, `AXIOM_AUDIT_OK modules=1 declarations=22`.
