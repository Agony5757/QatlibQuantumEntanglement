# B26 batch 52 · source and proof review

Baseline: `9ed4747a5335691aa0a236a04858206b96bb7780`.
Lean evidence: `f88f7aca045742407374411453fef261a3dde99e`.
Seven original research papers, 103 fixed-source pages, 48 claims and 127 compiled theorems.

The source receipt records three independently rebuilt caches and the version, licence evidence and SHA-256 of every PDF. The arXiv API returned no licence URL for these seven records and no licence statement was detected in the fixed PDF text; this is recorded without inferring a default licence. No arXiv version stamp was detected in the fixed CausalOrder23 PDF text; its version evidence is the arXiv submission history and the version-specific PDF URL. All seven identities are registry-verified. Two source findings are recorded as errata; neither is counted as positive proof coverage.

| Paper | Math | Asymptotic | Circuit | Resource | Paper | Claim-level result |
| --- | --- | --- | --- | --- | --- | --- |
| OptimalGates22 | C | N/A | C | C | C | c001–c007 C |
| KeyEntangle07 | C | C | C | C | C | c001–c006 C |
| NonDistill11 | C | N/A | N/A | N/A | C | c001–c008 C |
| QubitRecycle23 | C | N/A | C | C | C | c001–c006 C |
| ChannelShape24 | C | C | C | C | C | c001–c006 C, c004 carries e001 |
| AssistedDist11 | C | C | C | C | C | c001–c009 C, c006 carries e001 |
| CausalOrder23 | C | N/A | C | C | C | c001–c006 C |

All 55 paper/claim reports pass with restricted evidence, giving 48 individual C claims and seven C papers, and both finding reports pass. These grades certify finite supporting results, not full original theorems. No open claim or unverified numerical result is counted as a proof delivery.

## Checked mathematical boundaries

- OptimalGates22: CNOT-family concurrence/success algebra, state-dependent weight normalization and printed numerical comparisons. The unnumbered Example II.1 output after Eq. (11) is `3(4x²-1)/(5-4x+8x²)` with success probability equal to the denominator over 9. The Eq. (16) recurrence was independently recomputed: concurrence is zero for `x≤1/2` and `x(2x-1)` otherwise, with success probability `(1+x²)/2`. Eq. (18) gives `|x|≤2|x|/(1+x²)` on `|x|≤1`. Eq. (21) is the conditional second-round probability, multiplied separately for the overall probability. Eq. (28) is `2r/(1+r²)` with `r=√(x²+y²)` and gives `r≤C'` for `r≤1`. SU(4) optimization, complete POVM maps, global optimality, integrations and numerical search remain open.
- KeyEntangle07: scalar key/entanglement error bounds, converse error formulas and endpoints. The X-converse has the square form `1-(1-δ/2)²`; no operational or asymptotic equivalence is inferred from scalar support. Channel constructions, trace-norm/fidelity proofs and the asymptotic `KD=YQ` and `ED=YC` identities remain open.
- NonDistill11: four-label direct-sum laws including the leading S, finite class counts and generalized-GHZ normalization. The count `21-3=18` excludes SNMM without asserting its existence. Operator separability/distillability equivalences, rank examples, SNMM existence and the full multipartite characterizations remain open.
- QubitRecycle23: partial-transpose eigenvalue signs, branch-sum identities and exact reported numerical comparisons. The negative eigenvalue is `-αβ(γ-1)²/2`. Full reflected matrices, POVM filtering, survival optimization, simulations and the synchronization construction remain open.
- ChannelShape24: code yields, recurrence weights, Greedy alpha/gamma signs, the `pQ*=0` comparison special case and VV/hash nonnegativity. Finding e001 (boundary, unrepaired): the Appendix D proof of Theorem 2 asserts the intermediate bound `β≤pI`, which is false for the valid Pauli probabilities `(3/5,1/10,1/5,1/20,1/20)`, where `α=7/10` and `β=4/5`; the two squared-factor comparisons are reversed as well. Only the `pQ*=0` numerator is factored and proved nonnegative, as supplemental result s001; the counterexample is supplemental result s002. General Q-choice optimality, stabilizer/AEM/BPM semantics, asymptotic rates and numerical regions remain open.
- AssistedDist11: scalar min-cut bounds and strict-hashing implications. Finding e001 (counterexample, unrepaired): the explicit Eq. (37) example has normalized amplitudes `1/√2,1/2,1/2`; `S(B)=S(BC₂)=1` gives `I(C₂⟩B)=0` and Eq. (38) gives `I(AC⟩B)=0`; the direct joint entropies give `I(A⟩BC)=H₂(1/4)`, `I(A⟩B)=-H₂(1/4)` and `L=0`, so the printed approximate value `0.40` is refuted and the example does not demonstrate a nontrivial random-coding rate. `I(C⟩A)=-1` remains a merging obstruction. The corrected evaluation is supplemental result s001. One-shot regularization, random-coding achievability, full LOCC protocols and positivity of both cut rates remain open.
- CausalOrder23: finite Bell components, commutator algebra, exact printed comparisons and the identical-pure-resource teleportation identity. The noise channel normalizes, and identical pure resources give the switched cross term `q_mn s_nm=q_mm s_nn`, hence no noise reduction. Full controlled circuits, M/T/L normalization, numerical parameter regions and operational advantage remain open.

Local verification: `LINT_OK modules=502`, root build 4578 jobs and `AXIOM_AUDIT_OK modules=503 declarations=7061`.
Compiled registry: 2361 declarations in this repository's modules, 2234 retained and exactly 127 new theorem links.
Remote leaf verification: `25cb84b427fc46f78951e1105a0f170d`, AssistedDist11 at the same Lean commit, `AXIOM_AUDIT_OK modules=1 declarations=33`.
