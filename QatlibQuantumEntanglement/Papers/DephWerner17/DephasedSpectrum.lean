module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dephased-Werner partial-transpose and quasiprobability thresholds

ArXiv:1708.03109v2, Eqs. (12)–(17), (28)–(32). The scaled eigenvalue
identities make the threshold signs explicit without invoking the full SEP proof.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DephWerner17

/-- Shared qubit PT/QP threshold from Eqs. (14) and (28). -/
noncomputable def qubitThreshold (lambda : ℝ) : ℝ := 1 / (1 + |lambda|)

/-- Scaled qubit partial-transpose eigenvalue `1-alpha*(1+|lambda|)`. -/
def qubitScaledEigenvalue (alpha lambda : ℝ) : ℝ := 1 - alpha - alpha * |lambda|

/-- The qubit eigenvalue factors through its printed threshold. -/
theorem qubitScaledEigenvalue_eq (alpha lambda : ℝ) :
    qubitScaledEigenvalue alpha lambda = (1 + |lambda|) * (qubitThreshold lambda - alpha) := by
  have h : 1 + |lambda| ≠ 0 := by positivity
  unfold qubitScaledEigenvalue qubitThreshold
  field_simp [h]
  ring

/-- Above the qubit threshold, the scaled partial-transpose eigenvalue is negative. -/
theorem qubitScaledEigenvalue_neg {alpha lambda : ℝ} (h : qubitThreshold lambda < alpha) :
    qubitScaledEigenvalue alpha lambda < 0 := by
  rw [qubitScaledEigenvalue_eq]
  have hden : 0 < 1 + |lambda| := by positivity
  nlinarith [mul_pos hden (sub_pos.mpr h)]

/-- Qutrit QP threshold from Eq. (31). -/
noncomputable def qutritQpThreshold (lambda : ℝ) : ℝ := 1 / (1 + 2 * |lambda|)

/-- Qutrit PT threshold from Eq. (16). -/
noncomputable def qutritPptThreshold (lambda01 lambda02 : ℝ) : ℝ :=
  2 / (2 + |lambda02| + Real.sqrt (8 * |lambda01| ^ 2 + |lambda02| ^ 2))

/-- Scaled lower qutrit partial-transpose eigenvalue from Eq. (13). -/
noncomputable def qutritScaledEigenvalue (alpha lambda01 lambda02 : ℝ) : ℝ :=
  2 - 2 * alpha - alpha * |lambda02| -
    alpha * Real.sqrt (8 * |lambda01| ^ 2 + |lambda02| ^ 2)

/-- The qutrit lower eigenvalue factors through its printed threshold. -/
theorem qutritScaledEigenvalue_eq (alpha lambda01 lambda02 : ℝ) :
    qutritScaledEigenvalue alpha lambda01 lambda02 =
      (2 + |lambda02| + Real.sqrt (8 * |lambda01| ^ 2 + |lambda02| ^ 2)) *
        (qutritPptThreshold lambda01 lambda02 - alpha) := by
  have h : 2 + |lambda02| + Real.sqrt (8 * |lambda01| ^ 2 + |lambda02| ^ 2) ≠ 0 := by
    positivity
  unfold qutritScaledEigenvalue qutritPptThreshold
  field_simp [h]
  ring

/-- Above the qutrit PT threshold, the scaled lower eigenvalue is negative. -/
theorem qutritScaledEigenvalue_neg {alpha lambda01 lambda02 : ℝ}
    (h : qutritPptThreshold lambda01 lambda02 < alpha) :
    qutritScaledEigenvalue alpha lambda01 lambda02 < 0 := by
  rw [qutritScaledEigenvalue_eq]
  have hden : 0 < 2 + |lambda02| + Real.sqrt (8 * |lambda01| ^ 2 + |lambda02| ^ 2) := by
    positivity
  nlinarith [mul_pos hden (sub_pos.mpr h)]

/-- Without dephasing, the qutrit QP and PT thresholds coincide at one third. -/
theorem no_dephasing_thresholds :
    qutritQpThreshold 1 = 1 / 3 ∧ qutritPptThreshold 1 1 = 1 / 3 := by
  have hsqrt : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [qutritQpThreshold, qutritPptThreshold, hsqrt]

/-- In the complete-dephasing limit, both thresholds approach one. -/
theorem complete_dephasing_thresholds :
    qutritQpThreshold 0 = 1 ∧ qutritPptThreshold 0 0 = 1 := by
  norm_num [qutritQpThreshold, qutritPptThreshold]

end QatlibQuantumEntanglement.Papers.DephWerner17
