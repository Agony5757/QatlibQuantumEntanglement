module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal KGT violation in the ideal bilocal scenario

ArXiv:2211.08153v1, §III, Eqs. (16)–(18), and the passive-sharing threshold of §IV.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FullNetShare22

/-- `R^{C-NS}` of Eq. (16) for the ideal bilocal singlet strategy with planar settings. -/
noncomputable def kgtCns (θ₁ θ₂ θ₃ θ₄ : ℝ) : ℝ :=
  Real.cos θ₂ * (2 * Real.cos θ₃ + Real.cos θ₄) + Real.sin θ₁ * (Real.sin θ₃ - Real.sin θ₄) -
    (1 / 2 : ℝ) * Real.sin θ₂ * (2 * Real.sin θ₃ + Real.sin θ₄)

/-- `R^{NS-C}` of Eq. (17) for the same strategy. -/
noncomputable def kgtNsC (θ₁ θ₂ θ₃ θ₄ : ℝ) : ℝ :=
  Real.cos θ₂ * (Real.cos θ₃ + 2 * Real.cos θ₄) + Real.sin θ₁ * (Real.sin θ₃ - Real.sin θ₄) -
    (1 / 2 : ℝ) * Real.sin θ₂ * (Real.sin θ₃ + 2 * Real.sin θ₄)

/-- At the ideal settings `θ₁ = π/2`, `θ₂ = 0`, `θ₄ = -θ₃`, both KGT expressions
reduce to `3 cos θ₃ + 2 sin θ₃`. -/
theorem kgt_ideal_settings (θ : ℝ) :
    kgtCns (Real.pi / 2) 0 θ (-θ) = 3 * Real.cos θ + 2 * Real.sin θ ∧
      kgtNsC (Real.pi / 2) 0 θ (-θ) = 3 * Real.cos θ + 2 * Real.sin θ := by
  constructor <;> simp [kgtCns, kgtNsC, Real.cos_neg, Real.sin_neg] <;> ring

/-- Exact square identity behind Eq. (18). -/
theorem three_cos_two_sin_sq (θ : ℝ) :
    (3 * Real.cos θ + 2 * Real.sin θ) ^ 2 = 13 - (3 * Real.sin θ - 2 * Real.cos θ) ^ 2 := by
  linear_combination 13 * Real.sin_sq_add_cos_sq θ

/-- Eq. (18): the ideal KGT value `3 cos θ + 2 sin θ` never exceeds `√13`. -/
theorem three_cos_two_sin_le (θ : ℝ) : 3 * Real.cos θ + 2 * Real.sin θ ≤ Real.sqrt 13 := by
  by_cases hneg : 3 * Real.cos θ + 2 * Real.sin θ < 0
  · exact hneg.le.trans (Real.sqrt_nonneg _)
  rw [Real.le_sqrt (by linarith) (by positivity)]
  rw [three_cos_two_sin_sq]
  linarith [sq_nonneg (3 * Real.sin θ - 2 * Real.cos θ)]

/-- Equality in Eq. (18) at the printed optimum `θ₃ = arccos (3 / √13)`. -/
theorem ideal_value_eq (θ : ℝ) (hc : Real.cos θ = 3 / Real.sqrt 13)
    (hs : Real.sin θ = 2 / Real.sqrt 13) :
    3 * Real.cos θ + 2 * Real.sin θ = Real.sqrt 13 := by
  have h13 : (Real.sqrt 13) ^ 2 = (13 : ℝ) := Real.sq_sqrt (by positivity)
  rw [hc, hs]
  field_simp
  nlinarith

/-- The maximal ideal violation `√13 ≈ 3.6055` exceeds the KGT bound `3`. -/
theorem sqrt13_gt_three : 3 < Real.sqrt 13 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- Passive sharing: `R₁ = √13 · G` exceeds the KGT bound exactly when `G ≥ 3 / √13`. -/
theorem passive_threshold (G : ℝ) :
    3 ≤ Real.sqrt 13 * G ↔ 3 / Real.sqrt 13 ≤ G := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num)), mul_comm]

end QatlibQuantumEntanglement.Papers.FullNetShare22
