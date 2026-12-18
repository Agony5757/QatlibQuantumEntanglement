module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite deterministic Bell correction and SPDC accounting

ArXiv:2110.04970v1, §§II–IV and Appendix A. The finite labels do not
certify the optical tomography or the measured experimental uncertainties.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OneStepPur21

/-- The four Bell components in the input polarization mixture. -/
inductive BellComponent where
  | phiPlus | phiMinus | psiPlus | psiMinus
  deriving DecidableEq

/-- Ideal spatial-mode heralding and correction returns every component to Φ+. -/
def correctedComponent (_ : BellComponent) : BellComponent := .phiPlus

theorem correctedComponent_deterministic (component : BellComponent) :
    correctedComponent component = .phiPlus := rfl

theorem bellComponent_count :
    [BellComponent.phiPlus, .phiMinus, .psiPlus, .psiMinus].length = 4 := by
  norm_num

/-- Bit-flip noise uses weights F and 1−F. -/
theorem bitflip_weights_normalized (F : ℝ) : F + (1 - F) = 1 := by ring

/-- Each of the three non-target Bell states has weight (1−F)/3 under white noise. -/
noncomputable def whiteOther (F : ℝ) : ℝ := (1 - F) / 3

theorem white_weights_normalized (F : ℝ) : F + 3 * whiteOther F = 1 := by
  unfold whiteOther
  ring

theorem white_weights_perfect : whiteOther 1 = 0 := by
  norm_num [whiteOther]

/-- Bit-flip duty cycle with identity duration tI and σx duration tX. -/
noncomputable def bitflipDuty (tI tX : ℝ) : ℝ := tX / (tI + tX)

theorem bitflipDuty_seventy : bitflipDuty 3 7 = 7 / 10 := by
  norm_num [bitflipDuty]

theorem bitflipDuty_fifty : bitflipDuty 5 5 = 1 / 2 := by
  norm_num [bitflipDuty]

theorem bitflipDuty_thirty : bitflipDuty 7 3 = 3 / 10 := by
  norm_num [bitflipDuty]

/-- Three equal nonidentity intervals complete a ten-second white-noise schedule. -/
theorem white_schedule_normalized (tI : ℝ) : tI + 3 * ((10 - tI) / 3) = 10 := by ring

/-- The efficiency comparison Ps/Ps⁴ for one versus four source pairs. -/
noncomputable def efficiencyRatio (ps : ℝ) : ℝ := ps / ps ^ 4

theorem efficiencyRatio_eq {ps : ℝ} (hp : ps ≠ 0) : efficiencyRatio ps = 1 / ps ^ 3 := by
  unfold efficiencyRatio
  field_simp [hp]

/-- The printed Ps=0.001 gives exactly 10⁹ in this idealized ratio. -/
theorem reported_efficiency : efficiencyRatio 0.001 = 1000000000 := by
  norm_num [efficiencyRatio]

/-- The smallest listed post-purification value exceeds the 70% white-noise input. -/
theorem reported_white_fidelity_gain : (0.268 : ℝ) < 0.980 := by
  norm_num

/-- The smallest listed post-purification value exceeds the 30% bit-flip input. -/
theorem reported_bitflip_fidelity_gain : (0.693 : ℝ) < 0.984 := by
  norm_num

end QatlibQuantumEntanglement.Papers.OneStepPur21
