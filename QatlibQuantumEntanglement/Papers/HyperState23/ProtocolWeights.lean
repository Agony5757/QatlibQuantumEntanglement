module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph protocol weights and finite recovery certificates

ArXiv:2301.11341v2, §§II–V. Graph-state operator semantics and numerical
sequence optimization remain separate from these exact finite identities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.HyperState23

/-- Toggling a hyperedge is involutive. -/
theorem edgeToggle_involutive (present : Bool) : (!(!present)) = present := by
  cases present <;> rfl

/-- A repeated Pauli-Z local correction cancels. -/
theorem localCorrection_roundtrip (error : Bool) : ((error.xor true).xor true) = error := by
  cases error <;> rfl

/-- Dephasing has unit total channel weight. -/
theorem dephasing_weights_normalized (p : ℝ) :
    p + (1 - p) / 2 + (1 - p) / 2 = 1 := by ring

/-- Depolarizing has unit total channel weight across the four branches, including the inner identity. -/
theorem depolarizing_weights_normalized (p : ℝ) :
    p + 4 * ((1 - p) / 4) = 1 := by ring

/-- The nonidentity white-noise weight is nonnegative for p≤1. -/
theorem whiteNoise_weight_nonneg {p : ℝ} (n : ℕ) (hp : p ≤ 1) :
    0 ≤ (1 - p) / 2 ^ n := by positivity

/-- Table II: adaptive white-noise threshold improves the reported S1 value. -/
theorem adaptive_white_threshold : (0.5876 : ℝ) < 0.5878 := by norm_num

/-- Table II: adaptive dephasing threshold improves the reported S1 value. -/
theorem adaptive_dephasing_threshold : (0.7747 : ℝ) < 0.7803 := by norm_num

/-- Table II: adaptive depolarizing threshold improves the reported S1 value. -/
theorem adaptive_depolarizing_threshold : (0.8132 : ℝ) < 0.8136 := by norm_num

/-- Table IV: the six-qubit white-noise sequence has the displayed strict improvement. -/
theorem sixQubit_white_threshold : (0.3017 : ℝ) < 0.3341 := by norm_num

/-- Protocol 2 has a strictly positive reported output increase in the tested example. -/
theorem recycling_reported_gain : (0 : ℝ) < 0.4 / 100 := by norm_num

/-- The three-step lower idealized copy estimate used before the detailed 8^m refinement. -/
theorem threeStep_copy_lower_bound : 8 ^ 3 = 512 := by norm_num

end QatlibQuantumEntanglement.Papers.HyperState23
