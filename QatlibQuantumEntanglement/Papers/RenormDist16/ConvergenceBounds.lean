module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite scalar bounds for MPO entanglement renormalization

ArXiv:1503.04822v1, Theorems 1–2 and Eqs. (8)–(12). The MPO, norm and
perturbation proofs are not replaced by these elementary scalar checks.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RenormDist16

/-- The analytic epsilon bound in Theorem 1. -/
noncomputable def epsilonBound (tau : ℝ) : ℝ := (1 - tau ^ 4) / (7 * (1 + tau ^ 4))

theorem epsilonBound_pos {tau : ℝ} (h : tau ^ 4 < 1) : 0 < epsilonBound tau := by
  unfold epsilonBound
  exact div_pos (sub_pos.mpr h) (by positivity)

theorem epsilonBound_zero : epsilonBound 0 = 1 / 7 := by
  norm_num [epsilonBound]

/-- The post-selective double-step noise bound in Eq. (10). -/
noncomputable def doubleStepNoise (eps : ℝ) : ℝ := 4 * (1 + eps ^ 2) * eps ^ 2

theorem doubleStepNoise_nonneg (eps : ℝ) : 0 ≤ doubleStepNoise eps := by
  unfold doubleStepNoise
  positivity

theorem doubleStepNoise_zero : doubleStepNoise 0 = 0 := by
  norm_num [doubleStepNoise]

/-- The inverse condition-number prefactor in Eq. (12) is positive in its stated domain. -/
theorem conditionInverse_pos {k : ℝ} (hk : 2 * k < 1) : 0 < 1 / (1 - 2 * k) := by
  positivity

/-- The five-qubit transfer map is iterated by fifth powers. -/
def transferDepth (rounds : ℕ) : ℕ := 5 ^ rounds

theorem transferDepth_zero : transferDepth 0 = 1 := rfl

theorem transferDepth_succ (rounds : ℕ) : transferDepth (rounds + 1) = 5 * transferDepth rounds := by
  simp [transferDepth, pow_succ, mul_comm]

/-- The deterministic protocol has the exact positive threshold 1/33. -/
noncomputable def errorCorrectionThreshold : ℝ := 1 / 33

theorem errorCorrectionThreshold_pos : 0 < errorCorrectionThreshold := by
  norm_num [errorCorrectionThreshold]

theorem errorCorrectionThreshold_lt_recurrence : errorCorrectionThreshold < epsilonBound 0 := by
  norm_num [errorCorrectionThreshold, epsilonBound]

end QatlibQuantumEntanglement.Papers.RenormDist16
