module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Werner swapping and binary-input purification weights

ArXiv:2212.01463v1, §II and Table II: the Werner swap update is used by the capacity model,
and binary-input purification retains the two squared Bell weights.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QSwitchPurif22

/-- Fidelity after swapping two equal Werner inputs of fidelity `F`. -/
noncomputable def wernerSwap (F : ℝ) : ℝ := 1 / 4 + 3 / 4 * ((4 * F - 1) / 3) ^ 2

/-- Noiseless Werner inputs swap to unit fidelity. -/
theorem wernerSwap_one : wernerSwap 1 = 1 := by norm_num [wernerSwap]

/-- The midpoint Werner input has swapped fidelity one third. -/
theorem wernerSwap_half : wernerSwap (1 / 2) = 1 / 3 := by norm_num [wernerSwap]

/-- Success denominator for purification of a binary Bell-diagonal input. -/
def binarySuccess (F : ℝ) : ℝ := F ^ 2 + (1 - F) ^ 2

/-- Output target-fidelity weight for a binary Bell-diagonal input. -/
noncomputable def binaryPurifiedFidelity (F : ℝ) : ℝ := F ^ 2 / binarySuccess F

/-- The binary purification success probability is positive away from the endpoints. -/
theorem binarySuccess_pos {F : ℝ} (hF0 : 0 < F) (hF1 : F < 1) : 0 < binarySuccess F := by
  unfold binarySuccess
  positivity

/-- The target and error branches have normalized conditional weights. -/
theorem binaryPurification_add_error {F : ℝ} (h : binarySuccess F ≠ 0) :
    binaryPurifiedFidelity F + (1 - F) ^ 2 / binarySuccess F = 1 := by
  unfold binaryPurifiedFidelity binarySuccess at *
  field_simp

/-- Same-outcome purification strictly improves binary-input fidelity above one half. -/
theorem binaryPurifiedFidelity_gt {F : ℝ} (hF : 1 / 2 < F) (hF1 : F < 1) :
    F < binaryPurifiedFidelity F := by
  have hF0 : 0 < F := by linarith
  have hden := binarySuccess_pos hF0 hF1
  unfold binaryPurifiedFidelity
  rw [lt_div_iff₀ hden]
  have hprod : 0 < F * (1 - F) * (2 * F - 1) :=
    mul_pos (mul_pos hF0 (sub_pos.mpr hF1)) (by linarith)
  unfold binarySuccess
  nlinarith

end QatlibQuantumEntanglement.Papers.QSwitchPurif22
