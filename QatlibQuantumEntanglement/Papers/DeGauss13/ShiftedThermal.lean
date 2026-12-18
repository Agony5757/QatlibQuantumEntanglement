module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted-thermal weights, finite Hankel minors and small squeezing

ArXiv:1304.1592v1, Eq. (8), Proposition 1 and Appendix C. The finite
normalization and determinant calculations isolate the photocounting structure.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DeGauss13

/-- Weight of the shifted-thermal distribution at photon index `n`. -/
noncomputable def shiftedThermalWeight (nbar : ℝ) (n : ℕ) : ℝ :=
  (1 / (nbar + 1)) * (nbar / (nbar + 1)) ^ n

/-- Successive shifted-thermal weights differ by the thermal ratio. -/
theorem shiftedThermalWeight_succ {nbar : ℝ} (hn : 0 < nbar) (n : ℕ) :
    shiftedThermalWeight nbar (n + 1) = shiftedThermalWeight nbar n * (nbar / (nbar + 1)) := by
  have h : nbar + 1 ≠ 0 := by positivity
  unfold shiftedThermalWeight
  rw [pow_succ]
  field_simp [h]

/-- Shifted-thermal weights are positive for positive thermal mean. -/
theorem shiftedThermalWeight_pos {nbar : ℝ} (hn : 0 < nbar) (n : ℕ) :
    0 < shiftedThermalWeight nbar n := by
  unfold shiftedThermalWeight
  positivity

/-- Determinant of the leading two-by-two Hankel minor. -/
def hankelDet (p0 p1 p2 : ℝ) : ℝ := p0 * p2 - p1 ^ 2

/-- The shifted geometric distribution saturates the leading Hankel-minor inequality. -/
theorem shiftedThermal_hankelDet {nbar : ℝ} (hn : 0 < nbar) :
    hankelDet (shiftedThermalWeight nbar 0) (shiftedThermalWeight nbar 1)
      (shiftedThermalWeight nbar 2) = 0 := by
  have h : nbar + 1 ≠ 0 := by positivity
  unfold hankelDet shiftedThermalWeight
  field_simp [h]
  ring

/-- The balanced-mixture weights are normalized. -/
theorem balanced_mixture_normalized : (1 / 2 : ℝ) + (1 - 1 / 2) = 1 := by
  ring

/-- The conservative small-squeezing regime used in Appendix C. -/
def smallSqueezing (omega : ℝ) : Prop := 0 < |omega| ∧ |omega| ≤ 1e-3

/-- Small squeezing is nonzero and has squared magnitude at most `1e-6`. -/
theorem smallSqueezing_bounds {omega : ℝ} (h : smallSqueezing omega) :
    omega ≠ 0 ∧ omega ^ 2 ≤ 1e-6 := by
  rcases h with ⟨hpos, hbound⟩
  refine ⟨abs_pos.mp hpos, ?_⟩
  have hmul := mul_le_mul hbound hbound (abs_nonneg omega) (by norm_num : 0 ≤ (1e-3 : ℝ))
  rw [← sq_abs]
  norm_num at hmul
  nlinarith

end QatlibQuantumEntanglement.Papers.DeGauss13
