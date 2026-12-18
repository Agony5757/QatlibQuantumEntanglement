module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum-complementarity and magic-simplex finite certificates

ArXiv:1212.5046v2, Eqs. (1)–(8) and the experimental correlation table.
The MUB separability proof and tomographic uncertainty analysis remain in the source scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwistedBE13

/-- The separable MUB bound 1+(m−1)/d. -/
noncomputable def mubBound (d m : ℝ) : ℝ := 1 + (m - 1) / d

/-- A complete set of d+1 MUBs has separable bound two. -/
theorem mubBound_complete {d : ℝ} (hd : d ≠ 0) : mubBound d (d + 1) = 2 := by
  unfold mubBound
  field_simp [hd]
  ring

/-- Violating a valid separable bound gives a positive witness margin. -/
theorem complementarity_margin {value bound : ℝ} (h : bound < value) : 0 < value - bound := by
  linarith

/-- The theoretical direct-correlation coefficients sum to 2.079. -/
theorem direct_theory_sum : (0.675 : ℝ) + 3 * 0.468 = 2.079 := by norm_num

theorem direct_theory_witness : (2 : ℝ) - (0.675 + 3 * 0.468) = -0.079 := by
  rw [eq_neg_iff_add_eq_zero]
  norm_num [NNRatCast.ofScientific_eq_ite]

/-- The four experimental central values sum to 2.066. -/
theorem direct_experiment_sum :
    (0.667 : ℝ) + 0.463 + 0.469 + 0.467 = 2.066 := by norm_num

theorem direct_experiment_witness :
    (2 : ℝ) - (0.667 + 0.463 + 0.469 + 0.467) = -0.066 := by
  rw [eq_neg_iff_add_eq_zero]
  norm_num [NNRatCast.ofScientific_eq_ite]

/-- The tomographic PPT and complementarity values have the printed signs. -/
theorem tomographic_witness_signs :
    (0 : ℝ) < 0.0101 ∧ (2 : ℝ) - 2.032 = -0.032 := by
  rw [eq_neg_iff_add_eq_zero]
  norm_num [NNRatCast.ofScientific_eq_ite]

/-- The λ=3.5 Horodecki example also has a positive PT minimum and negative witness. -/
theorem horodecki_witness_signs :
    (0 : ℝ) < 0.012 ∧ (2 : ℝ) - 2.025 = -0.025 := by
  rw [eq_neg_iff_add_eq_zero]
  norm_num [NNRatCast.ofScientific_eq_ite]

/-- Direct settings for d=3, including normalization. -/
def directSettingsThree : ℕ := 3 ^ 2 + 3

/-- Overcomplete tomography settings d²−4d³+4d⁴ at d=3, without truncated subtraction. -/
def tomographySettingsThree : ℕ := 3 ^ 2 + 4 * 3 ^ 3 * (3 - 1)

theorem directSettingsThree_eq : directSettingsThree = 12 := by
  norm_num [directSettingsThree]

theorem tomographySettingsThree_eq : tomographySettingsThree = 225 := by
  norm_num [tomographySettingsThree]

theorem direct_settings_fewer : directSettingsThree < tomographySettingsThree := by
  norm_num [directSettingsThree, tomographySettingsThree]

end QatlibQuantumEntanglement.Papers.TwistedBE13
