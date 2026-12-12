module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# The bipartite feasible-region optimization over unit balls

Jafarizadeh, Heshmati and Aghayara, arXiv:0910.5413v1, §3.1, formulate
the product-state constraint using the objective `1 + Pᵀ A P'` and
two Euclidean unit balls. Its exact minimum is one minus the largest
singular value of the coefficient matrix, with the negative direction
chosen before taking the minimum.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConvexWitness09

open scoped InnerProductSpace

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The product-state objective in the relaxed feasible-region problem. -/
noncomputable def objective
    (T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I)
    (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J) : ℝ :=
  1 + ⟪u, T v⟫_ℝ

/-- The operator-norm lower bound applies throughout both unit balls. -/
theorem sub_opNorm_le_objective
    (T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I)
    (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    1 - ‖T‖ ≤ objective T u v := by
  have hTv : ‖T v‖ ≤ ‖T‖ := (T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg T) hv)
  have h := (abs_real_inner_le_norm u (T v)).trans
    ((mul_le_of_le_one_left (norm_nonneg (T v)) hu).trans hTv)
  rw [objective, sub_eq_add_neg]
  exact add_le_add_right (neg_le_of_abs_le h) 1

/-- A pair in the unit balls attains the operator-norm lower bound,
including when the coefficient map is zero. -/
theorem exists_objective_eq_sub_opNorm
    (T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I) :
    ∃ (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J),
      ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ objective T u v = 1 - ‖T‖ := by
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ J) 1).exists_isMaxOn
    ⟨0, by simp⟩ T.continuous.norm.continuousOn
  have hv' : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hupper : ‖T v‖ ≤ ‖T‖ :=
    (T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg T) hv')
  have hlower : ‖T‖ ≤ ‖T v‖ := by
    apply T.opNorm_le_bound (norm_nonneg _)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hs := hmax (a := ‖x‖⁻¹ • x) (by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, hn.ne'])
    change ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T v‖ at hs
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)] at hs
    exact (div_le_iff₀ hn).mp
      (by simpa only [mul_comm (‖x‖⁻¹), ← div_eq_mul_inv] using hs)
  have heq := le_antisymm hupper hlower
  by_cases hz : ‖T v‖ = 0
  · exact ⟨0, v, by simp, hv', by simp [objective, ← heq, hz]⟩
  · refine ⟨(-‖T v‖⁻¹) • T v, v, ?_, hv', ?_⟩
    · simp [norm_smul, hz]
    · rw [objective, real_inner_smul_left, real_inner_self_eq_norm_sq, ← heq]
      rw [pow_two, neg_mul, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, sub_eq_add_neg]

/-- The exact nonnegativity condition for the unit-ball relaxation in §3.1. -/
theorem objective_nonneg_on_unit_balls_iff
    (T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I) :
    (∀ (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J),
      ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → 0 ≤ objective T u v) ↔ ‖T‖ ≤ 1 := by
  constructor
  · intro h
    obtain ⟨u, v, hu, hv, heq⟩ := exists_objective_eq_sub_opNorm T
    exact sub_nonneg.mp (heq ▸ h u v hu hv)
  · intro h u v hu hv
    exact (sub_nonneg.mpr h).trans (sub_opNorm_le_objective T u v hu hv)

end QatlibQuantumEntanglement.Papers.ConvexWitness09
