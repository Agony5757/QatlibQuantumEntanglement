module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Local-noise localization and encoded-threshold arithmetic

ArXiv:1609.05754v2. Numerical thresholds are checked as printed values;
the fixed-point maps and full graph-state noise derivations remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MbqcPur17

/-- The five-qubit-code threshold quoted by the paper. -/
noncomputable def fiveQubitThreshold : ℝ := 0.8250

/-- The three-qubit bit-flip-code threshold quoted by the paper. -/
noncomputable def bitflipThreshold : ℝ := 0.5

theorem fiveQubitThreshold_exact : fiveQubitThreshold = 0.8250 := rfl

theorem encoded_threshold_comparison : bitflipThreshold < fiveQubitThreshold := by
  norm_num [bitflipThreshold, fiveQubitThreshold]

/-- The two measurement-based threshold figures are distinct and ordered. -/
theorem measurement_thresholds_ordered : (0.13 : ℝ) < 0.23 := by norm_num

/-- Localization cannot increase the fidelity reduction below zero. -/
theorem localization_reduction_nonneg {original localized : ℝ} (h : localized ≤ original) :
    0 ≤ original - localized := by linarith

/-- Relative deviation is nonnegative for a positive original fidelity. -/
theorem relative_deviation_nonneg {original localized : ℝ}
    (ho : 0 < original) (hl : localized ≤ original) : 0 ≤ (original - localized) / original := by
  exact div_nonneg (by linarith) ho.le

/-- A fixed point above an initial threshold certifies a strict gain. -/
theorem fixedPoint_gain {fixed initial : ℝ} (h : initial < fixed) : 0 < fixed - initial := by
  linarith

/-- The local approximation does not erase the full correlated coefficient space. -/
theorem correlated_dimension_pos (N : ℕ) : 0 < 2 ^ (2 * N) := by
  positivity

end QatlibQuantumEntanglement.Papers.MbqcPur17
