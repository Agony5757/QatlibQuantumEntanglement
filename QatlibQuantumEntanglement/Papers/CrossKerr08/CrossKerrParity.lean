module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite fidelity and yield formulas for cross-Kerr purification

ArXiv:0805.0032v1, Eqs. (9)–(16).
The results concern the printed scalar branches, not a general model of lossy Kerr media.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CrossKerr08

/-- Fidelity after the primary PDC selection, Eq. (9). -/
noncomputable def primaryFidelity (p1 p2 F : ℝ) : ℝ :=
  (p1 + p2 * F ^ 2 / 2) / (p1 + p2 * (F ^ 2 + (1 - F) ^ 2) / 2)

/-- The primary denominator exceeds its numerator by p2(1-F)²/2. -/
theorem primary_denominator_sub (p1 p2 F : ℝ) :
    (p1 + p2 * (F ^ 2 + (1 - F) ^ 2) / 2) - (p1 + p2 * F ^ 2 / 2) =
      p2 * (1 - F) ^ 2 / 2 := by
  ring

/-- Unit input fidelity is preserved whenever the displayed branch is nonzero. -/
theorem primary_perfect {p1 p2 : ℝ}
    (h : p1 + p2 * ((1 : ℝ) ^ 2 + (1 - 1) ^ 2) / 2 ≠ 0) :
    primaryFidelity p1 p2 1 = 1 := by
  simpa [primaryFidelity] using (div_self h)

/-- The primary output is at most one for nonnegative PDC probabilities. -/
theorem primary_le_one {p1 p2 F : ℝ} (hp2 : 0 ≤ p2)
    (h : 0 < p1 + p2 * (F ^ 2 + (1 - F) ^ 2) / 2) :
    primaryFidelity p1 p2 F ≤ 1 := by
  unfold primaryFidelity
  rw [div_le_one h]
  have hd := primary_denominator_sub p1 p2 F
  have hs : 0 ≤ p2 * (1 - F) ^ 2 / 2 := by positivity
  linarith

/-- Output fidelity for the two ideal-source Bell-bit-flip branches, Eq. (16). -/
noncomputable def idealFidelity (F : ℝ) : ℝ := F ^ 2 / (F ^ 2 + (1 - F) ^ 2)

/-- Both equal-phase outcomes are accepted, with total probability F²+(1-F)². -/
def equalPhaseAcceptance (F : ℝ) : ℝ := F ^ 2 + (1 - F) ^ 2

/-- The ideal-source output improves every nontrivial Bell-bit-flip input above one half. -/
theorem idealFidelity_improves {F : ℝ} (hF : 1 / 2 < F) (hF1 : F < 1) :
    F < idealFidelity F := by
  have hpos : 0 < F ^ 2 + (1 - F) ^ 2 := by positivity
  unfold idealFidelity
  rw [lt_div_iff₀ hpos]
  have hF0 : 0 < F := by linarith
  have hF1' : 0 < 1 - F := by linarith
  have hF2 : 0 < 2 * F - 1 := by linarith
  nlinarith [mul_pos (mul_pos hF0 hF1') hF2]

/-- The two equal-phase accepted outcomes have the stated joint probability. -/
theorem ideal_accepted_weight (F : ℝ) :
    F ^ 2 + (1 - F) ^ 2 = equalPhaseAcceptance F := by
  rfl

/-- Unit fidelity gives unit accepted weight and unit output fidelity. -/
theorem ideal_perfect : equalPhaseAcceptance 1 = 1 ∧ idealFidelity 1 = 1 := by
  norm_num [equalPhaseAcceptance, idealFidelity]

/-- Ratio of the QND2 yield to a PBS yield under the same normalization. -/
noncomputable def relativeYield (qnd pbs : ℝ) : ℝ := qnd / pbs

/-- Accepting both equal-phase branches gives exactly twice the one-branch yield. -/
theorem double_yield {pbs : ℝ} (h : pbs ≠ 0) : relativeYield (2 * pbs) pbs = 2 := by
  unfold relativeYield
  field_simp [h]

end QatlibQuantumEntanglement.Papers.CrossKerr08
