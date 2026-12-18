module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubly entangled photon correction and phase-purification gain

ArXiv:0810.2011v1, Eqs. (1)–(11). The ideal port correction is finite;
the wavelength-conversion and physical optical implementations remain separate.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DoublePur08

/-- The four polarization configurations before the two correcting wave plates. -/
inductive BitFlip where
  | none | alice | bob | both
  deriving DecidableEq

/-- The remaining phase label after the ideal first stage. -/
inductive Phase where
  | plus | minus
  deriving DecidableEq

/-- Every bit-flip configuration is retained and returned to its phase-labelled Bell state. -/
def correctBitFlip (phase : Phase) (_ : BitFlip) : Phase := phase

theorem correctBitFlip_keeps_all (phase : Phase) (error : BitFlip) :
    correctBitFlip phase error = phase := rfl

theorem bitflip_case_count : ([BitFlip.none, .alice, .bob, .both].length) = 4 := by
  norm_num

/-- The two coefficients after ideal first-stage correction. -/
noncomputable def correctedGood (F : ℝ) : ℝ := (4 * F + 3) / 7

noncomputable def correctedBad (F : ℝ) : ℝ := 4 * (1 - F) / 7

theorem corrected_weights_normalized (F : ℝ) : correctedGood F + correctedBad F = 1 := by
  unfold correctedGood correctedBad
  ring

/-- Eq. (11), the phase-selected output fidelity. -/
noncomputable def outputFidelity (F : ℝ) : ℝ :=
  (4 * F + 3) ^ 2 / (32 * F ^ 2 - 8 * F + 25)

theorem phase_denominator_pos (F : ℝ) : 0 < 32 * F ^ 2 - 8 * F + 25 := by
  nlinarith [sq_nonneg (F - 1 / 8)]

theorem outputFidelity_eq (F : ℝ) :
    outputFidelity F = (4 * F + 3) ^ 2 / (32 * F ^ 2 - 8 * F + 25) := rfl

/-- The exact improvement numerator, including the original factor seven. -/
theorem fidelity_gain (F : ℝ) :
    outputFidelity F - correctedGood F =
      4 * (4 * F + 3) * (8 * F - 1) * (1 - F) /
        (7 * (32 * F ^ 2 - 8 * F + 25)) := by
  unfold outputFidelity correctedGood
  rw [div_sub_div _ _ (phase_denominator_pos F).ne' (by norm_num : (7 : ℝ) ≠ 0)]
  congr 1 <;> ring

/-- The printed threshold 1/8 is exactly the interior improvement condition. -/
theorem fidelity_improves {F : ℝ} (hlo : 1 / 8 < F) (hhi : F < 1) :
    correctedGood F < outputFidelity F := by
  rw [← sub_pos, fidelity_gain]
  have h8 : 0 < 8 * F - 1 := by linarith
  have h4 : 0 < 4 * F + 3 := by linarith
  have h1 : 0 < 1 - F := by linarith
  exact div_pos (by positivity) (mul_pos (by norm_num) (phase_denominator_pos F))

theorem fidelity_at_threshold : outputFidelity (1 / 8) = correctedGood (1 / 8) := by
  norm_num [outputFidelity, correctedGood]

theorem outputFidelity_perfect : outputFidelity 1 = 1 := by
  norm_num [outputFidelity]

end QatlibQuantumEntanglement.Papers.DoublePur08
