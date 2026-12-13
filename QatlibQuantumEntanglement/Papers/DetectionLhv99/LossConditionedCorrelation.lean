module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The loss-conditioned singlet calculation

The polar-coordinate integrals and detector symmetrization in
arXiv:quant-ph/9905018v1, Eqs. (3) and (7)–(10).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DetectionLhv99

open Real MeasureTheory

/-- A binary real sign with a fixed value at the zero-probability equator. -/
noncomputable def sign (z : ℝ) : ℝ := if z < 0 then -1 else 1

private theorem mul_sign (z : ℝ) : z * sign z = |z| := by
  by_cases hz : z < 0
  · simp [sign, hz, abs_of_neg hz]
  · simp [sign, hz, abs_of_nonneg (le_of_not_gt hz)]

/-- Absolute latitude has integral one on the full polar interval. -/
theorem integral_abs_latitude : (∫ z : ℝ in -1..1, |z|) = 1 := by
  have hl : (∫ z : ℝ in -1..0, |z|) = ∫ z : ℝ in -1..0, -z := by
    apply intervalIntegral.integral_congr
    intro z hz
    exact abs_of_nonpos ((Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0) ▸ hz).2)
  have hr : (∫ z : ℝ in 0..1, |z|) = ∫ z : ℝ in 0..1, z := by
    apply intervalIntegral.integral_congr
    intro z hz
    exact abs_of_nonneg ((Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hz).1)
  have hab : IntervalIntegrable (fun z : ℝ => |z|) volume (-1) 0 :=
    continuous_id.abs.intervalIntegrable _ _
  have hbc : IntervalIntegrable (fun z : ℝ => |z|) volume 0 1 :=
    continuous_id.abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hab hbc,
    hl, hr, intervalIntegral.integral_neg, integral_id, integral_id]
  norm_num

/-- The probability of a detection in the lossy arm, using a uniform
latitude coordinate along the setting direction, is one half. -/
theorem detection_probability :
    (∫ z : ℝ in -1..1, |z|) / 2 = 1 / 2 := by rw [integral_abs_latitude]

/-- Angular average of the printed dot product in Bob-aligned coordinates. -/
noncomputable def angularAverage (α z : ℝ) : ℝ :=
  (∫ φ : ℝ in 0..2 * π, z * cos α + sqrt (1 - z ^ 2) * sin α * cos φ) / (2 * π)

/-- The azimuthal component integrates to zero on a full turn. -/
theorem angularAverage_eq (α z : ℝ) : angularAverage α z = z * cos α := by
  unfold angularAverage
  have h₀ : IntervalIntegrable (fun _ : ℝ => z * cos α) volume 0 (2 * π) :=
    intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun φ => sqrt (1 - z ^ 2) * sin α * cos φ) volume 0 (2 * π) :=
    (continuous_const.mul continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₀ h₁, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos]
  simp [Real.sin_two_pi]

/-- After conditioning on a coincidence, the angular-latitude model
has the printed singlet correlation for every angle between settings. -/
theorem conditioned_correlation (α : ℝ) :
    -(∫ z : ℝ in -1..1, angularAverage α z * sign z) = -cos α := by
  have h : (∫ z : ℝ in -1..1, angularAverage α z * sign z) =
      ∫ z : ℝ in -1..1, cos α * |z| := by
    apply intervalIntegral.integral_congr
    intro z _
    change angularAverage α z * sign z = cos α * |z|
    rw [angularAverage_eq, mul_comm z, mul_assoc, mul_sign]
  rw [h, intervalIntegral.integral_const_mul, integral_abs_latitude, mul_one]

/-- Uniformly deciding which arm is lossy gives each arm a marginal
detection probability of three quarters. -/
theorem symmetric_detection_probability :
    (((∫ z : ℝ in -1..1, |z|) / 2) + 1) / 2 = 3 / 4 := by
  rw [detection_probability]
  norm_num

end QatlibQuantumEntanglement.Papers.DetectionLhv99
