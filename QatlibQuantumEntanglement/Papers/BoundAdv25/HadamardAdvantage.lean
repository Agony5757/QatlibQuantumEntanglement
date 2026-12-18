module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hadamard task and finite copy visibility identities

ArXiv:2504.06395v1, Eqs. (2), (7) and (12). The finite matrix and scalar
calculations do not assert the general separable optimization or asymptotic limit.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundAdv25

/-- The four-by-four Hadamard coefficient matrix used by the communication task. -/
def hadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

/-- Distinct Hadamard rows are orthogonal and each row has squared norm four. -/
theorem hadamard_inner (i j : Fin 4) :
    (∑ k, hadamard i k * hadamard j k) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [hadamard, Fin.sum_univ_four]

/-- Every Hadamard row has four unit-magnitude entries. -/
theorem hadamard_row_sq_sum (i : Fin 4) : ∑ k, hadamard i k * hadamard i k = 4 := by
  simpa using hadamard_inner i i

/-- CCNR value of the explicit four-dimensional bound-entangled example. -/
noncomputable def exampleCcnr : ℝ := 3 / 2

/-- Score of the explicit single-copy protocol. -/
noncomputable def exampleScore : ℝ := 3 / 8

/-- Eq. (7) specializes the printed score to CCNR divided by four. -/
theorem exampleScore_eq_ccnr_div : exampleScore = exampleCcnr / 4 := by
  norm_num [exampleScore, exampleCcnr]

/-- The explicit single-copy score exceeds the D=4 separable upper bound. -/
theorem exampleScore_gt_separable : exampleScore > (4 : ℝ) / 16 := by
  norm_num [exampleScore]

/-- Critical visibility for N independent copies from Eq. (12). -/
noncomputable def criticalVisibility (N : ℕ) : ℝ := ((4 : ℝ) ^ N - 1) / ((6 : ℝ) ^ N - 1)

/-- One copy recovers the printed critical visibility three fifths. -/
theorem criticalVisibility_one : criticalVisibility 1 = 3 / 5 := by
  norm_num [criticalVisibility]

/-- Two copies give critical visibility three sevenths. -/
theorem criticalVisibility_two : criticalVisibility 2 = 3 / 7 := by
  norm_num [criticalVisibility]

/-- The communication-dimension ratio is the base of the single-copy score ratio. -/
theorem dimension_ratio_pow (N : ℕ) :
    (6 : ℝ) ^ N / 4 ^ N = (3 / 2) ^ N := by
  rw [← div_pow]
  norm_num

end QatlibQuantumEntanglement.Papers.BoundAdv25
