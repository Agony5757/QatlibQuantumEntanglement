# B26 batch 46 source and proof review

Lean evidence: `323dcd359ec66bffa9ba3bedb477c7efd0359520`.

Eight original research papers are registered with 36 independently checkable claims and 54 new compiled theorems. The score run covers 45 paper/claim/finding reports: 21 pass and 24 remain open. Nineteen individual claims are C, BoundComm12 is C at paper level, and NonlocalDist26/e001 is independently confirmed. Finite results support only the bounds stated in each Lean declaration.

| Paper | Math / asymptotic / circuit / resource | Paper and claim outcome |
|---|---|---|
| BoundAdv25 | C / C / D / C | D; c001, c002 and c004 are C; c003 remains open |
| NonidPur23 | C / N/A / C / C | D; c001–c003 are C; c004–c006 remain open |
| BoundComm12 | C / N/A / C / C | C; c001–c003 are C |
| CvMulticopy25 | C / D / C / C | D; c001 and c003 are C; c002 and c004 remain open |
| UpbTiles99 | C / D / C / C | D; c001 and c003 are C; c002 and c004–c006 remain open |
| ExchangePur15 | C / N/A / C / C | D; c001, c002 and c004 are C; c003 remains open |
| NonlocalDist26 | C / N/A / C / C | D; c003 and c004 are C; c001 and c002 remain open; e001 is confirmed |
| LocalPurif26 | C / D / C / C | D; c001 is C; c002–c005 remain open |

## Confirmed finding

NonlocalDist26/e001 is a counterexample to the displayed one-copy correlators in Eq. (4). At p=1, the state is Phi+, A0=Z, A1=X, B0=(-Z+X)/sqrt(2) and B1=(-Z-X)/sqrt(2). Exact expectations give A0B0=A0B1=-1/sqrt(2), A1B0=-A1B1=1/sqrt(2), and hence CHSH value zero. The printed correlators instead give 2sqrt(2). The finding affects the displayed one-copy calculation and the later optimal-circuit attribution; it does not by itself refute the independent general pure-state maximum or the multicopy comparison.

## Open boundaries

General separable optimization, full CCNR/PPT constructions, N-copy protocols and asymptotic limits remain open in BoundAdv25. NonidPur23 still owes optical residual recycling, arbitrary-N and phase-flip extensions and optimization. BoundComm12 retains the external resource-state and full measurement assumptions. CvMulticopy25 owes complete circuit semantics, mixed-state formulas and M-copy convergence. UpbTiles99 owes unextendibility, generalized constructions, separable measurement and regularized distillation results. ExchangePur15 owes general pulse derivation, reachability and Pareto optimality. NonlocalDist26 owes valid one-copy measurement formulas and multicopy optimality. LocalPurif26 owes graph-stabilizer semantics, adaptive strategies and numerical comparisons. The counterexample and all restricted results are kept separate from these open obligations.
