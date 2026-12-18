module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact scalar certificates for the PPT Bell counterexample

ArXiv:1405.4502v2, Eqs. (1)–(8) and Table I, checked against the page images.
The matrix partial-transpose calculation and SDP bounds remain separate from these scalar facts.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PeresBound14

/-- The four eigenvalues printed in Eq. (1). -/
noncomputable def eigenvalue : Fin 4 → ℝ
  | 0 => 3257 / 6884
  | 1 => 450 / 1721
  | 2 => 450 / 1721
  | 3 => 27 / 6884

/-- The printed spectrum is nonnegative and normalized. -/
theorem spectrum_normalization :
    (∀ i, 0 ≤ eigenvalue i) ∧ (∑ i, eigenvalue i) = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [eigenvalue]
  · norm_num [Fin.sum_univ_four, eigenvalue]

/-- Normalization of ψ2, with a²=131/2. -/
theorem psi2_norm_identity (a : ℝ) (ha : a ^ 2 = 131 / 2) :
    2 * (a / 12) ^ 2 + (1 / 60) ^ 2 + (3 / 10) ^ 2 = 1 := by
  nlinarith

/-- Normalization of ψ4. -/
theorem psi4_norm_identity : 3 * (1 / Real.sqrt 3) ^ 2 = 1 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [ne_of_gt hs]
  nlinarith

/-- Exact Bell value printed in Eq. (8). -/
noncomputable def bellValue : ℝ :=
  (-3386 + 18 * Real.sqrt 42 - 5 * Real.sqrt 131 + 45 * Real.sqrt 5502) / 43025

/-- Rational bounds sufficient to certify the sign of the three square roots. -/
theorem root_bounds :
    32 / 5 < Real.sqrt 42 ∧ Real.sqrt 131 < 23 / 2 ∧ 741 / 10 < Real.sqrt 5502 := by
  have h42 := Real.sq_sqrt (show 0 ≤ (42 : ℝ) by norm_num)
  have h131 := Real.sq_sqrt (show 0 ≤ (131 : ℝ) by norm_num)
  have h5502 := Real.sq_sqrt (show 0 ≤ (5502 : ℝ) by norm_num)
  have hn42 := Real.sqrt_nonneg 42
  have hn131 := Real.sqrt_nonneg 131
  have hn5502 := Real.sqrt_nonneg 5502
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- The analytic Bell expression is strictly positive. -/
theorem bellValue_pos : 0 < bellValue := by
  obtain ⟨h42, h131, h5502⟩ := root_bounds
  unfold bellValue
  apply div_pos
  · nlinarith
  · norm_num

/-- The analytical and numerical PPT violations respect the printed ordering. -/
theorem numerical_violation_order :
    (263144 / 1000000000 : ℝ) < 265260 / 1000000000 ∧
      (265260 / 1000000000 : ℝ) < 480120 / 1000000000 := by
  have hden : (0 : ℝ) < 1000000000 := by norm_num
  norm_num [div_lt_div_iff_of_pos_right hden]

/-- The reported Bob min-entropy lower bounds are positive for both settings. -/
theorem randomness_table_positive :
    0 < (42320 / 100000000 : ℝ) ∧ 0 < (36191 / 100000000 : ℝ) ∧
      0 < (42310 / 100000000 : ℝ) ∧ 0 < (36530 / 100000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

end QatlibQuantumEntanglement.Papers.PeresBound14
