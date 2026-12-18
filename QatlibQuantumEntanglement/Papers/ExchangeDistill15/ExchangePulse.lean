module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse exchange-pulse fidelity and fixed points

ArXiv:1508.00364v2, Eqs. (17), (19) and (39)–(41).
The scalar c denotes cos(2α); no differentiability or global Pareto optimality is assumed here.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExchangeDistill15

/-- Inverse-pulse output fidelity with c = cos(2α), independent of anisotropy. -/
noncomputable def inverseOutput (F c : ℝ) : ℝ :=
  1 / 2 + (3 - 12 * F ^ 2) / ((F - 1) * (4 * F - 1) * c - F * (4 * F + 7) - 7)

/-- Zero pulse area leaves every nonnegative input fidelity unchanged. -/
theorem inverseOutput_cos_zero {F : ℝ} (hF : 0 ≤ F) : inverseOutput F 1 = F := by
  have hd : (F - 1) * (4 * F - 1) * 1 - F * (4 * F + 7) - 7 = -12 * F - 6 := by ring
  have h : -12 * F - 6 ≠ 0 := by nlinarith
  have hhalf : ((-12 * F - 6) / 2) / (-12 * F - 6) = 1 / 2 := by
    rw [div_eq_iff h]
    ring
  unfold inverseOutput
  rw [hd, ← hhalf, ← add_div]
  apply (div_eq_iff h).mpr
  ring

/-- One half is a fixed point for every inverse-pulse area. -/
theorem inverseOutput_fixed_half (c : ℝ) : inverseOutput (1 / 2) c = 1 / 2 := by
  norm_num [inverseOutput]

/-- Unit fidelity is another fixed point for every inverse-pulse area. -/
theorem inverseOutput_fixed_one (c : ℝ) : inverseOutput 1 c = 1 := by
  norm_num [inverseOutput]

/-- Output at the optimal inverse Heisenberg pulse from Eq. (19). -/
noncomputable def optimalOutput (F : ℝ) : ℝ := (16 * F ^ 2 + F + 1) / (8 * F ^ 2 + 2 * F + 8)

/-- The optimal denominator is strictly positive for every real input fidelity. -/
theorem optimal_denominator_pos (F : ℝ) : 0 < 8 * F ^ 2 + 2 * F + 8 := by
  nlinarith [sq_nonneg (4 * F + 1)]

/-- The c=-1 inverse pulse specializes to the printed optimal output. -/
theorem inverseOutput_cos_pi (F : ℝ) : inverseOutput F (-1) = optimalOutput F := by
  have h := optimal_denominator_pos F
  have hd : (F - 1) * (4 * F - 1) * (-1) - F * (4 * F + 7) - 7 =
      -(8 * F ^ 2 + 2 * F + 8) := by ring
  have hn : -(8 * F ^ 2 + 2 * F + 8) ≠ 0 := neg_ne_zero.mpr (ne_of_gt h)
  have hhalf : ((8 * F ^ 2 + 2 * F + 8) / 2) / (8 * F ^ 2 + 2 * F + 8) = 1 / 2 := by
    rw [div_eq_iff (ne_of_gt h)]
    ring
  unfold inverseOutput optimalOutput
  rw [hd, ← hhalf, div_neg, ← neg_div, ← add_div]
  congr 1
  ring

/-- The optimal pulse strictly improves every input fidelity strictly between one half and one. -/
theorem optimalOutput_improves {F : ℝ} (hlo : 1 / 2 < F) (hhi : F < 1) : F < optimalOutput F := by
  have h := optimal_denominator_pos F
  have hp : 0 < (1 - F) * (4 * F - 1) * (2 * F - 1) := by
    exact mul_pos (mul_pos (sub_pos.mpr hhi) (by linarith)) (by linarith)
  unfold optimalOutput
  rw [lt_div_iff₀ h]
  nlinarith

/-- Numerator of the identified three-pair family with c = cos(3r). -/
def threePairNumerator (F c : ℝ) : ℝ :=
  16 * (4 * F ^ 2 - 5 * F + 1) * c + 226 * F ^ 2 + F + 16

/-- Denominator of the identified three-pair family with c = cos(3r). -/
def threePairDenominator (F c : ℝ) : ℝ :=
  32 * (4 * F ^ 2 - 5 * F + 1) * c + 128 * F ^ 2 + 2 * F + 113

/-- At c=1 the three-pair coefficients reduce to the printed Fmax coefficients. -/
theorem threePair_at_one (F : ℝ) :
    threePairNumerator F 1 = 290 * F ^ 2 - 79 * F + 32 ∧
      threePairDenominator F 1 = 256 * F ^ 2 - 158 * F + 145 := by
  constructor
  · unfold threePairNumerator
    ring
  · unfold threePairDenominator
    ring

end QatlibQuantumEntanglement.Papers.ExchangeDistill15
