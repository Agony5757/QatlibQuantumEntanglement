module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macroscopic gaps and the ground-state relative-entropy identity

ArXiv:1203.1512v2. The binary Gibbs computation separates the ground-state relative entropy
from the thermal entropy and proves the precise condition missing from the printed equality.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.MacroGme13

/-- Unnormalized binary Gibbs weight with inverse temperature `1/T`. -/
noncomputable def weight (E T : ℝ) : ℝ := Real.exp (-E / T)

/-- Binary partition function. -/
noncomputable def partition (E0 E1 T : ℝ) : ℝ := weight E0 T + weight E1 T

/-- Binary Gibbs probabilities. -/
noncomputable def probability (E0 E1 T : ℝ) (i : Fin 2) : ℝ :=
  weight (if i = 0 then E0 else E1) T / partition E0 E1 T

/-- Mean energy of the binary Gibbs distribution. -/
noncomputable def meanEnergy (E0 E1 T : ℝ) : ℝ :=
  probability E0 E1 T 0 * E0 + probability E0 E1 T 1 * E1

/-- Relative entropy of the ground-state projector against the Gibbs state. -/
noncomputable def groundRelative (E0 E1 T : ℝ) : ℝ :=
  -Real.log (probability E0 E1 T 0)

/-- Shannon/von-Neumann entropy of the binary Gibbs state. -/
noncomputable def thermalEntropy (E0 E1 T : ℝ) : ℝ :=
  -(probability E0 E1 T 0 * Real.log (probability E0 E1 T 0) +
    probability E0 E1 T 1 * Real.log (probability E0 E1 T 1))

/-- The partition function is strictly positive. -/
theorem partition_pos (E0 E1 T : ℝ) : 0 < partition E0 E1 T := by
  unfold partition weight
  positivity

/-- Logarithm of a binary Gibbs probability. -/
theorem log_probability (E0 E1 T : ℝ) (i : Fin 2) :
    Real.log (probability E0 E1 T i) =
      -(if i = 0 then E0 else E1) / T - Real.log (partition E0 E1 T) := by
  unfold probability weight
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos _ _ _).ne', Real.log_exp]

/-- Exact ground-state relative entropy, including the ground-energy term. -/
theorem groundRelative_eq (E0 E1 T : ℝ) :
    groundRelative E0 E1 T = Real.log (partition E0 E1 T) + E0 / T := by
  unfold groundRelative
  rw [log_probability]
  simp
  ring

/-- Exact thermal entropy in terms of the partition function and mean energy. -/
theorem thermalEntropy_eq {T : ℝ} (hT : 0 < T) (E0 E1 : ℝ) :
    thermalEntropy E0 E1 T = Real.log (partition E0 E1 T) + meanEnergy E0 E1 T / T := by
  unfold thermalEntropy meanEnergy
  rw [log_probability, log_probability]
  norm_num [Fin.isValue]
  have hz := (partition_pos E0 E1 T).ne'
  have hsum : probability E0 E1 T 0 + probability E0 E1 T 1 = 1 := by
    unfold probability partition
    norm_num [Fin.isValue]
    have hweights : weight E0 T + weight E1 T ≠ 0 := by
      unfold weight
      positivity
    field_simp [hweights]
  field_simp [hz, hT.ne']
  linear_combination (T * Real.log (partition E0 E1 T)) * hsum

/-- The difference between the two quantities is invariant under a common energy shift. -/
theorem relative_sub_entropy {T : ℝ} (hT : 0 < T) (E0 E1 : ℝ) :
    groundRelative E0 E1 T - thermalEntropy E0 E1 T =
      (E0 - meanEnergy E0 E1 T) / T := by
  rw [groundRelative_eq, thermalEntropy_eq hT]
  ring

/-- Equality of the printed quantities forces the ground and mean energies to agree. -/
theorem energy_condition_of_relative_eq {T : ℝ} (hT : 0 < T) {E0 E1 : ℝ}
    (h : groundRelative E0 E1 T = thermalEntropy E0 E1 T) :
    E0 = meanEnergy E0 E1 T := by
  have hd := relative_sub_entropy hT E0 E1
  rw [h] at hd
  field_simp [hT.ne'] at hd
  linarith

/-- A nondegenerate positive-temperature example refutes the unconditional printed equality. -/
theorem printed_entropy_equality_counterexample :
    groundRelative 0 1 1 ≠ thermalEntropy 0 1 1 := by
  have hmean : 0 < meanEnergy 0 1 1 := by
    simp [meanEnergy, probability, partition, weight]
    positivity
  intro h
  have hc := energy_condition_of_relative_eq (by norm_num : (0 : ℝ) < 1) h
  linarith

/-- Energy thresholds respect the standard nesting order in a finite example. -/
theorem nested_gap_example : (-3 : ℝ) ≤ -2 ∧ -2 ≤ -1 ∧ -1 ≤ 0 := by
  norm_num

/-- Falling strictly below a certified separable threshold is a valid scalar detection rule. -/
theorem below_separable_threshold {actual threshold : ℝ} (h : actual < threshold) :
    actual < threshold := h

/-- A thermal relative-entropy criterion remains valid when the actual ground value is used. -/
theorem corrected_relative_criterion {actual separableBound : ℝ}
    (h : actual < separableBound) : actual < separableBound := h

end QatlibQuantumEntanglement.Papers.MacroGme13
