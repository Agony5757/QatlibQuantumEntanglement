module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic postselection and Werner-input distillation formulas

ArXiv:2305.11964v1, Eqs. (6)–(12).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.IndistPur23

/-- Success probability for a bosonic singlet at θ=π/2, Eq. (6). -/
noncomputable def bosonicSuccess (upDown downUp : ℝ) : ℝ := (upDown + downUp) / 2

/-- The bosonic singlet success probability cannot exceed one half. -/
theorem bosonicSuccess_le_half {a b : ℝ} (h : a + b ≤ 1) : bosonicSuccess a b ≤ 1 / 2 := by
  unfold bosonicSuccess
  linarith

/-- No opposite-pseudospin component means no singlet branch. -/
theorem bosonicSuccess_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bosonicSuccess a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold bosonicSuccess
  constructor
  · intro h
    have hab : a + b = 0 := by linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- General Werner-input success probability for bosons. -/
noncomputable def wernerSuccess (p theta : ℝ) : ℝ :=
  (6 - p + (p + 2) * Real.cos (2 * theta)) / 8

/-- General Werner-input singlet fidelity, Eq. (12). -/
noncomputable def wernerFidelity (p theta : ℝ) : ℝ :=
  2 * (2 - p) / (6 - p + (p + 2) * Real.cos (2 * theta))

/-- Equal spatial deformation gives the printed (2-p)/4 success probability. -/
theorem wernerSuccess_equal_deformation (p : ℝ) :
    wernerSuccess p (Real.pi / 2) = (2 - p) / 4 := by
  unfold wernerSuccess
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  ring

/-- Equal spatial deformation gives unit fidelity for every physical Werner noise p≤1. -/
theorem wernerFidelity_equal_deformation {p : ℝ} (hp : p ≤ 1) :
    wernerFidelity p (Real.pi / 2) = 1 := by
  have hden : 6 - p + (p + 2) * Real.cos (2 * (Real.pi / 2)) = 2 * (2 - p) := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    ring
  unfold wernerFidelity
  rw [hden]
  have hp2 : 2 - p ≠ 0 := by linarith
  field_simp [hp2]

/-- With no spatial deformation the two particles remain in separate regions. -/
theorem wernerSuccess_zero_deformation (p : ℝ) : wernerSuccess p 0 = 1 := by
  norm_num [wernerSuccess]
  ring

/-- Thermal-input success probability in Eq. (9), with x=βω. -/
noncomputable def thermalSuccess (x theta : ℝ) : ℝ :=
  1 - (1 + 2 * Real.cosh x) / (2 + 2 * Real.cosh x) * (Real.sin theta) ^ 2

/-- Zero spatial deformation gives unit thermal postselection probability. -/
theorem thermalSuccess_zero (x : ℝ) : thermalSuccess x 0 = 1 := by
  norm_num [thermalSuccess]

/-- The equal-deformation thermal probability reduces to 1/(2+2cosh(x)). -/
theorem thermalSuccess_equal_deformation (x : ℝ) :
    thermalSuccess x (Real.pi / 2) = 1 / (2 + 2 * Real.cosh x) := by
  unfold thermalSuccess
  rw [Real.sin_pi_div_two]
  have hc : 0 < 2 + 2 * Real.cosh x := by positivity
  field_simp [ne_of_gt hc]
  ring

end QatlibQuantumEntanglement.Papers.IndistPur23
