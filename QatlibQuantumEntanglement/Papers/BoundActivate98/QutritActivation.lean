module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-round fidelity update in the two-qutrit activation protocol

ArXiv:quant-ph/9806058v1, Eqs. (4), (7)–(8): the successful equal-outcome branch of the
bilateral-XOR activation protocol.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundActivate98

/-- Unnormalized postselection weight in Eqs. (7)–(8). -/
def activationDenom (F α : ℝ) : ℝ := 2 * F + (1 - F) * (5 - α)

/-- Success probability `P_{F→F'}` of Eq. (7). -/
noncomputable def activationProbability (F α : ℝ) : ℝ := activationDenom F α / 7

/-- Updated source fidelity `F'` of Eq. (8). -/
noncomputable def activationFidelity (F α : ℝ) : ℝ := 2 * F / activationDenom F α

/-- The printed success denominator is positive for the stated state and family parameters. -/
theorem activationDenom_pos {F α : ℝ} (hF0 : 0 < F) (hF1 : F < 1) (hα : α ≤ 5) :
    0 < activationDenom F α := by
  have hprod : 0 ≤ (1 - F) * (5 - α) :=
    mul_nonneg (sub_nonneg.mpr hF1.le) (sub_nonneg.mpr hα)
  dsimp [activationDenom]
  linarith

/-- Every one-round success probability is nonzero in the stated parameter range. -/
theorem activationProbability_pos {F α : ℝ} (hF0 : 0 < F) (hF1 : F < 1) (hα : α ≤ 5) :
    0 < activationProbability F α :=
  div_pos (activationDenom_pos hF0 hF1 hα) (by norm_num)

/-- Eq. (7) is normalized by the same denominator appearing in Eq. (8). -/
theorem activationProbability_mul_seven (F α : ℝ) :
    7 * activationProbability F α = activationDenom F α := by
  unfold activationProbability
  ring

/-- Eq. (8) strictly increases every initial fidelity in `(0,1)` whenever `3 < α ≤ 5`. -/
theorem activationFidelity_gt {F α : ℝ} (hF0 : 0 < F) (hF1 : F < 1)
    (hα3 : 3 < α) (hα5 : α ≤ 5) : F < activationFidelity F α := by
  have hden := activationDenom_pos hF0 hF1 hα5
  unfold activationFidelity
  rw [lt_div_iff₀ hden]
  have hneg : (1 - F) * (3 - α) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hF1) (sub_neg.mpr hα3)
  dsimp [activationDenom]
  nlinarith

/-- The fixed endpoint `F = 1` has fidelity one and unit postselection weight. -/
theorem activationFidelity_at_one (α : ℝ) : activationFidelity 1 α = 1 := by
  norm_num [activationFidelity, activationDenom]

end QatlibQuantumEntanglement.Papers.BoundActivate98
