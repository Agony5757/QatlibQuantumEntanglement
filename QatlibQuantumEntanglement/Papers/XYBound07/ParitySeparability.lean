module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parity blocks and incomplete separability

ArXiv:0705.0386v2, Appendix and Fig. 2: parity symmetry removes the displayed
off-pattern entries; PPT external and NPT central bipartitions have distinct signs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.XYBound07

/-- A four-dimensional parity block with the zero pattern used by the XY reduction. -/
def parityBlock (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![a, 0, 0, d], ![0, b, e, 0], ![0, e, c, 0], ![d, 0, 0, f]]

/-- Entries forbidden by parity vanish at every choice of the remaining parameters. -/
theorem parityBlock_offPattern_zero (a b c d e f : ℝ) :
    parityBlock a b c d e f 0 1 = 0 ∧ parityBlock a b c d e f 0 2 = 0 ∧
      parityBlock a b c d e f 1 3 = 0 ∧ parityBlock a b c d e f 2 3 = 0 := by
  norm_num [parityBlock]

/-- The four diagonal entries are the specified local and correlation parameters. -/
theorem parityBlock_diag (a b c d e f : ℝ) :
    parityBlock a b c d e f 0 0 = a ∧ parityBlock a b c d e f 1 1 = b ∧
      parityBlock a b c d e f 2 2 = c ∧ parityBlock a b c d e f 3 3 = f := by
  norm_num [parityBlock]

/-- Signature of incomplete separability from the two external and one central minima. -/
def incompleteSeparability (external₁ external₂ central : ℝ) : Prop :=
  0 ≤ external₁ ∧ 0 ≤ external₂ ∧ central < 0

/-- Incomplete separability includes a strictly NPT central bipartition. -/
theorem incompleteSeparability_central_npt {external₁ external₂ central : ℝ}
    (h : incompleteSeparability external₁ external₂ central) : central < 0 := h.2.2

/-- Both external bipartitions satisfy the scalar PPT sign condition. -/
theorem incompleteSeparability_external_ppt {external₁ external₂ central : ℝ}
    (h : incompleteSeparability external₁ external₂ central) :
    0 ≤ external₁ ∧ 0 ≤ external₂ := ⟨h.1, h.2.1⟩

/-- A nonnegative external minimum cannot also be strictly negative. -/
theorem external_ppt_not_npt {external₁ external₂ central : ℝ}
    (h : incompleteSeparability external₁ external₂ central) : ¬external₁ < 0 := by
  exact not_lt_of_ge h.1

end QatlibQuantumEntanglement.Papers.XYBound07
