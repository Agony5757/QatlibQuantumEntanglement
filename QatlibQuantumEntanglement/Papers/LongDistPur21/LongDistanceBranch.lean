module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-pair long-distance purification and efficiency factors

ArXiv:2101.07441v2, Eqs. (1)–(3) and Supplement Eqs. (S6)–(S8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LongDistPur21

/-- Acceptance probability of the two same-output branches. -/
def acceptance (F1 F2 : ℝ) : ℝ := F1 * F2 + (1 - F1) * (1 - F2)

/-- Conditional polarization fidelity after purification. -/
noncomputable def outputFidelity (F1 F2 : ℝ) : ℝ := F1 * F2 / acceptance F1 F2

/-- Acceptance is positive for two input fidelities strictly between zero and one. -/
theorem acceptance_pos {F1 F2 : ℝ}
    (h1 : 0 < F1) (hF1 : F1 < 1) (h2 : 0 < F2) (hF2 : F2 < 1) : 0 < acceptance F1 F2 := by
  unfold acceptance
  positivity

/-- Accepted target and alternate weights normalize to one. -/
theorem accepted_weights_sum {F1 F2 : ℝ}
    (h1 : 0 < F1) (hF1 : F1 < 1) (h2 : 0 < F2) (hF2 : F2 < 1) :
    outputFidelity F1 F2 + ((1 - F1) * (1 - F2)) / acceptance F1 F2 = 1 := by
  unfold outputFidelity acceptance
  rw [← add_div]
  exact div_self (ne_of_gt (acceptance_pos h1 hF1 h2 hF2))

/-- The output fidelity exceeds the first input in the stated interior regime. -/
theorem outputFidelity_gt_left {F1 F2 : ℝ}
    (h1 : 0 < F1) (hF1 : F1 < 1) (h2 : 1 / 2 < F2) (hF2 : F2 < 1) :
    F1 < outputFidelity F1 F2 := by
  have h2pos : 0 < F2 := by linarith
  rw [outputFidelity, lt_div_iff₀ (acceptance_pos h1 hF1 h2pos hF2)]
  have hprod : 0 < F1 * ((1 - F1) * (2 * F2 - 1)) :=
    mul_pos h1 (mul_pos (sub_pos.mpr hF1) (by linarith))
  unfold acceptance
  nlinarith

/-- The output fidelity exceeds the second input in the stated interior regime. -/
theorem outputFidelity_gt_right {F1 F2 : ℝ}
    (h1 : 1 / 2 < F1) (hF1 : F1 < 1) (h2 : 0 < F2) (hF2 : F2 < 1) :
    F2 < outputFidelity F1 F2 := by
  have h1pos : 0 < F1 := by linarith
  rw [outputFidelity, lt_div_iff₀ (acceptance_pos h1pos hF1 h2 hF2)]
  have hprod : 0 < F2 * ((1 - F2) * (2 * F1 - 1)) :=
    mul_pos h2 (mul_pos (sub_pos.mpr hF2) (by linarith))
  unfold acceptance
  nlinarith

/-- One-pair/two-pair efficiency ratio `4/(Ps*eta)`. -/
noncomputable def efficiencyRatio (Ps eta : ℝ) : ℝ := 4 / (Ps * eta)

/-- The efficiency ratio undoes the source and transmission factors exactly. -/
theorem efficiencyRatio_mul_factors {Ps eta : ℝ} (hPs : Ps ≠ 0) (heta : eta ≠ 0) :
    efficiencyRatio Ps eta * (Ps * eta) = 4 := by
  exact div_mul_cancel₀ _ (mul_ne_zero hPs heta)

/-- The printed source factor and ideal factor give the total efficiency estimate. -/
theorem printed_total_efficiency_factor : 4 * (1.65 * 10 ^ 3 : ℝ) = 6.6 * 10 ^ 3 := by
  norm_num

end QatlibQuantumEntanglement.Papers.LongDistPur21
