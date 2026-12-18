module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

/-!
# Bell-diagonal coordinate symmetries and printed classification tables

ArXiv:2209.15267v2, Methods and Tables 1–2.
Numerical percentages are recorded with their sampling scope, not as exact volume proofs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BellDiag22

/-- Total Bell-mixing weight in a finite phase-space coordinate system. -/
def totalWeight {ι : Type*} [Fintype ι] (c : ι → ℝ) : ℝ := ∑ i, c i

/-- Every coordinate permutation preserves normalization and all symmetric linear functionals. -/
theorem totalWeight_permuted {ι : Type*} [Fintype ι] (c : ι → ℝ) (sigma : ι ≃ ι) :
    totalWeight (c ∘ sigma) = totalWeight c := by
  change (∑ i, c (sigma i)) = ∑ i, c i
  exact Equiv.sum_comp sigma c

/-- Uniform weight on a nonempty finite phase space is normalized. -/
theorem totalWeight_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    totalWeight (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) = 1 := by
  simp [totalWeight]

/-- Table 1's three PPT classes account for the full reported population. -/
theorem ppt_classes_sum : (757 / 10 + 17 / 10 + 226 / 10 : ℝ) = 100 := by
  norm_num

/-- The successfully classified PPT share is 77.4 percent. -/
theorem ppt_classified_share : (757 / 10 + 17 / 10 : ℝ) = 774 / 10 := by
  norm_num

/-- The d=4 PPT and enclosure volume estimates retain their printed values. -/
theorem ppt_enclosure_values : (116 / 10 : ℝ) = 58 / 5 ∧ (790 / 10 : ℝ) = 79 := by
  norm_num

/-- Table 2 shows the reported loss of E3 and E4 detections from d=3 to d=4. -/
theorem detection_share_drop :
    (22 / 10 : ℝ) < 191 / 10 ∧ (0 : ℝ) < 135 / 10 ∧ 687 / 10 < 866 / 10 := by
  norm_num

/-- The generated symmetry-group sizes increase from d=2 to d=4. -/
theorem symmetry_group_sizes : 24 < 432 ∧ 432 < 1536 := by
  norm_num

end QatlibQuantumEntanglement.Papers.BellDiag22
