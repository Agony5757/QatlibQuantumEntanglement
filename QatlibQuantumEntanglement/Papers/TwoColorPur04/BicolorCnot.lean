module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-like two-color graph-state purification

ArXiv:quant-ph/0405045v2, Eqs. (21)–(22) and the single-step resource
accounting in §III A. The scalar `m` is `2^(N_A)-1` in the printed model.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoColorPur04

/-- Acceptance weight of the binary-like recurrence step. -/
noncomputable def binarySuccess (F m : ℝ) : ℝ := F ^ 2 + (1 - F) ^ 2 / m

/-- Normalized target coefficient after one binary-like recurrence step. -/
noncomputable def binaryOutput (F m : ℝ) : ℝ := F ^ 2 / binarySuccess F m

/-- Positive target weight and positive error multiplicity give positive acceptance. -/
theorem binarySuccess_pos {F m : ℝ} (hF : 0 < F) (hm : 0 < m) : 0 < binarySuccess F m := by
  unfold binarySuccess
  positivity

/-- The accepted target and error coefficients sum to one. -/
theorem binary_weights_sum {F m : ℝ} (hF : 0 < F) (hm : 0 < m) :
    binaryOutput F m + ((1 - F) ^ 2 / m) / binarySuccess F m = 1 := by
  unfold binaryOutput binarySuccess
  rw [← add_div]
  field_simp [ne_of_gt hm]

/-- Eq. (22) strictly amplifies the target above the printed attracting-point threshold. -/
theorem binaryOutput_strictly_improves {F m : ℝ}
    (hm : 0 < m) (hF0 : 0 < F) (hF1 : F < 1) (hthreshold : 1 / (m + 1) < F) :
    F < binaryOutput F m := by
  have hm1 : 0 < m + 1 := by linarith
  have ht : 0 < (m + 1) * F - 1 := by
    have h := (div_lt_iff₀ hm1).mp hthreshold
    nlinarith
  have hprod : 0 < F * ((1 - F) * ((m + 1) * F - 1)) :=
    mul_pos hF0 (mul_pos (sub_pos.mpr hF1) ht)
  rw [binaryOutput, lt_div_iff₀ (binarySuccess_pos hF0 hm)]
  unfold binarySuccess
  field_simp [ne_of_gt hm]
  nlinarith

/-- Mean number of input copies consumed per accepted output. -/
noncomputable def expectedCopies (K : ℝ) : ℝ := 2 / K

/-- Efficiency of a two-copy step with acceptance probability `K`. -/
noncomputable def stepEfficiency (K : ℝ) : ℝ := K / 2

/-- Expected resource and efficiency are reciprocal up to their conventional factor. -/
theorem expectedCopies_mul_stepEfficiency {K : ℝ} (hK : K ≠ 0) :
    expectedCopies K * stepEfficiency K = 1 := by
  unfold expectedCopies stepEfficiency
  field_simp

/-- Efficiencies of independent purification steps multiply. -/
noncomputable def totalEfficiency (K L : ℝ) : ℝ := stepEfficiency K * stepEfficiency L

/-- The two-step efficiency is `K*L/4`. -/
theorem totalEfficiency_eq (K L : ℝ) : totalEfficiency K L = K * L / 4 := by
  unfold totalEfficiency stepEfficiency
  ring

end QatlibQuantumEntanglement.Papers.TwoColorPur04
