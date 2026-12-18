module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequency-controlled acceptance, output fidelities and conversion efficiency

ArXiv:2304.01470v2, Table I, Scenarios 1–3 and Eq. (9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HyperDistill23

/-- Accepted Scenario-3 weight `Fp+A`, independent of frequency fidelity. -/
def scenarioYield (Fp A : ℝ) : ℝ := Fp + A

/-- Scenario-3 output fidelity after postselection. -/
noncomputable def scenario3Output (Fp Ff A : ℝ) : ℝ :=
  (Fp * Ff + A * (1 - Ff)) / scenarioYield Fp A

/-- Positive polarization weight and nonnegative PF weight give positive yield. -/
theorem scenarioYield_pos {Fp A : ℝ} (hFp : 0 < Fp) (hA : 0 ≤ A) : 0 < scenarioYield Fp A := by
  unfold scenarioYield
  positivity

/-- Scenario-3 accepted target and alternate weights normalize to one. -/
theorem scenario3_weights_sum {Fp Ff A : ℝ} (hFp : 0 < Fp) (hA : 0 ≤ A) :
    scenario3Output Fp Ff A + (Fp * (1 - Ff) + A * Ff) / scenarioYield Fp A = 1 := by
  unfold scenario3Output scenarioYield
  rw [← add_div]
  have h : Fp + A ≠ 0 := ne_of_gt (scenarioYield_pos hFp hA)
  field_simp [h]
  ring

/-- Scenario 1 is the `A=0` branch and returns frequency fidelity exactly. -/
theorem scenario3_zero_A (Fp Ff : ℝ) (hFp : 0 < Fp) : scenario3Output Fp Ff 0 = Ff := by
  unfold scenario3Output scenarioYield
  field_simp [ne_of_gt hFp]
  ring

/-- Scenario-2 output is the printed sum of accepted weights. -/
def scenario2Output (Fp Ff : ℝ) : ℝ := Fp * Ff + (1 - Fp) * (1 - Ff)

/-- Scenario-2 has the same output as the long-distance accepted numerator. -/
theorem scenario2_at_one (Ff : ℝ) : scenario2Output 1 Ff = Ff := by
  unfold scenario2Output
  ring

/-- Scenario-1 fidelity with conversion efficiency `eta`, from Eq. (9). -/
noncomputable def convertedScenario1 (Fp Ff eta : ℝ) : ℝ :=
  Fp * Ff / (Fp + (1 - eta) * (1 - Fp))

/-- Unit conversion efficiency recovers the ideal Scenario-1 output. -/
theorem convertedScenario1_unit (Fp Ff : ℝ) (hFp : 0 < Fp) : convertedScenario1 Fp Ff 1 = Ff := by
  unfold convertedScenario1
  field_simp [ne_of_gt hFp]
  ring

/-- Shared auxiliary-error acceptance weight from Fig. 3. -/
def auxiliaryAccept (Fp Fa : ℝ) : ℝ := Fp * Fa + (1 - Fp) * (1 - Fa)

/-- Shared auxiliary-error output fidelity. -/
noncomputable def auxiliaryOutput (Fp Fa : ℝ) : ℝ := Fp * Fa / auxiliaryAccept Fp Fa

/-- The shared auxiliary formula improves fidelity above one-half auxiliary fidelity. -/
theorem auxiliaryOutput_improves {Fp Fa : ℝ}
    (hFp : 0 < Fp) (hFp1 : Fp < 1) (hFa : 1 / 2 < Fa) (hFa1 : Fa < 1) :
    Fp < auxiliaryOutput Fp Fa := by
  have hFa0 : 0 < Fa := by linarith
  have hden : 0 < auxiliaryAccept Fp Fa := by
    unfold auxiliaryAccept
    positivity
  rw [auxiliaryOutput, lt_div_iff₀ hden]
  have hprod : 0 < Fp * ((1 - Fp) * (2 * Fa - 1)) :=
    mul_pos hFp (mul_pos (sub_pos.mpr hFp1) (by linarith))
  unfold auxiliaryAccept
  nlinarith

end QatlibQuantumEntanglement.Papers.HyperDistill23
