# B21 batch 11 source review

The batch covers B21 works 81–88 in group order. The [portable roster](../batch-roster.json)
records the titles, work identities, versioned PDFs, SHA-256 digests and reading locations.
The [source receipts](../source-receipts/batch-11.json) identify the downloads and action
needed to reproduce them. The [ordinary consumer](../../verification/B21Batch11Consumer.lean)
imports each paper leaf and uses its compiled results.

| Work | Fixed source and model | Verified result |
| --- | --- | --- |
| CpDistance25 | 2506.03773v2, §2 Theorem 2.1 and Example 2.2, with positive finite input and output dimensions and the unnormalized Hermitian Choi matrix. | The trace-identity Choi matrix is the identity, the shift dominates on positive inputs, and the least nonnegative CP shift is the nonnegative part of the negative minimum eigenvalue. The transpose example has Choi trace 2 in local dimension two. |
| RenyiPpt08 | 0803.0479v2, Eqs. (1), (6)–(7) and the product-input part of the comparison, on finite Kraus sums. | For all finite Kraus arrays and both inputs, the pulled-back exchange expectation equals the bilinear output purity. For a positive interaction, the regrouped functional is positive and normalized when the normalization denominator is nonzero. |
| RecurWit13 | 1311.2638v1, Eq. (3) and Theorem 1, on reference-qubit blocks. | One recursive step preserves the trace for every previous complex-linear map in positive finite dimension. The first member has the printed reduction entries and preserves positivity on every positive qubit input. |
| RealignMom22 | 2209.05066v1, Theorems 1–3, Corollary 1 and its centered singular-value bound. | Finite nonnegative moments give both Hankel quadratic-form families and the CCNR moment inequality, including the rectangular Gram definition. Both marginals of the equal correlated-bit mixture are half-identity, and the exact centered moments violate the printed Corollary 1. |
| QuenchWit23 | 2307.03735v2, Eqs. (4), (9), (11) and (15), for finite product mixtures and a qubit at each site. | The mixture expansion and fixed local expectation give exact cancellation. The printed one-qubit quarter turn pulls Z back to Y, so the connected output vanishes whenever one local mixture family consists of real symmetric states. |
| FullSpanWit15 | 1501.00768v1, Eq. (3) and Proposition 2.2, using finite vectors and the PSD Choi representation of the completely positive face. | The zero-product vectors span exactly when the positive part of their expectation-annihilator face is trivial. The converse constructs a nonzero rank-one PSD operator from a functional separating the proper span. |
| CvFilter21 | 2104.07510v2, Eqs. (2), (3), and (20)–(25), on finite matrices in the preferred basis. | A product filter acts locally on each positive product summand and has trace-one normalization at nonzero success trace. The weak realignment trace is the flip expectation after partial transpose and is bounded by one on PPT states. |
| PptExtreme07 | 0704.3348v1, §II, Eqs. (6)–(8) and (14), on trace-one finite PPT matrices. | A strictly weighted mixture has the common kernel on each of the two matrix slices. Pseudoinverse square-root conjugation gives a common feasible radius for every traceless Hermitian double-supported direction. The resulting two-way criterion exactly characterizes finite PPT extremality. |

## Edition and source findings

For work 81, v2 is the edition identified by the intake title and the QAtlas record.
The October 2026 v3 edition is retitled and studies a different scope. Example 2.2 in
v2 prints a qubit transpose spectrum with zero sum, although the actual transpose Choi
matrix is the swap and has trace two.

The proof preceding Corollary 1 of work 84 uses the square root of the product of the
purity defects. For the separable mixture of the two matching basis outcomes, the
centered moments are 1/4 and 1/8, and each marginal purity is 1/2. The printed coefficient
gives 1/32, which is less than the squared second moment 1/16.

## Remaining source obligations

- CpDistance25 retains the general directional distance, higher levels of k-positivity,
  the geometric decomposition, and the witness examples.
- RenyiPpt08 retains positivity of the pulled-back flip from the PPT-inducing channel
  hypothesis, the exchangeability and infinite extension argument, and the full
  additivity theorem including its other channel families.
- RecurWit13 retains the inductive positivity beyond the base qubit, the negative Choi
  eigenvector, indecomposability, and the characterization of optimality and structural approximation.
- RealignMom22 retains the source's particular Werner threshold computation and higher
  centered example analyses. The centered moment coefficient follows from the given
  enhanced trace-norm inequality.
- QuenchWit23 retains higher qubit registers, qudit rotations, imaginary classes,
  Hubbard evolution, the quench schedule, and measurement-efficiency comparisons.
- FullSpanWit15 retains the equivalence over every multipartite partial conjugation,
  the supplied three-qubit X-shaped family, and its exposedness and optimality claims.
- CvFilter21 retains the continuous-variable Fock and Gaussian models, noiseless
  amplification and attenuation, the optical scheme, and its success probabilities.
- PptExtreme07 retains the rank inequality (19), projection-product algorithm,
  eigenvalue-boundary search and numerical rank classification.
