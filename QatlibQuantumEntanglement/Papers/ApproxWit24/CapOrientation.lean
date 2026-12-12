module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# The halfspaces in the spherical approximation model

Dai and Bao, arXiv:2402.14755v2, §4.1, Eqs. (4)–(5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ApproxWit24

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set obtained by removing the caps with the literal inequality in Eq. (4). -/
def printedCapIntersection (normal : ι → E) (offset : ℝ) : Set E :=
  Metric.closedBall 0 1 \ ⋃ i, {x : E | x ∈ Metric.closedBall 0 1 ∧ ⟪x, normal i⟫ < offset}

/-- Opposite unit directions make the literal Eq. (4) intersection
empty at a strictly positive offset. -/
theorem printedCapIntersection_empty_of_opposite (normal : ι → E) {offset : ℝ} (hoffset : 0 < offset)
    (i j : ι) (hopposite : normal j = -normal i) :
    printedCapIntersection normal offset = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hside (k : ι) : offset ≤ ⟪x, normal k⟫ := by
    apply le_of_not_gt
    intro hlt
    exact hx.2 (Set.mem_iUnion.mpr ⟨k, hx.1, hlt⟩)
  have hi := hside i
  have hj := hside j
  rw [hopposite, inner_neg_right] at hj
  linarith

/-- Intersection of the halfspaces that retain the origin at positive offset. -/
def inwardHalfspaces (normal : ι → E) (offset : ℝ) : Set E :=
  {x : E | ∀ i, ⟪x, normal i⟫ ≤ offset}

/-- A unit-normal covering set gives both radial bounds for the
correctly oriented halfspace approximation. -/
theorem covering_halfspaces_sandwich (normal : ι → E) (hn : ∀ i, ‖normal i‖ = 1)
    {offset ε : ℝ} (hoffset : 0 ≤ offset) (hε : 0 ≤ ε)
    (hgap : 0 < 1 - ε ^ 2 / 2)
    (hcover : ∀ u : E, ‖u‖ = 1 → ∃ i, ‖u - normal i‖ ≤ ε) :
    Metric.closedBall (0 : E) offset ⊆ inwardHalfspaces normal offset ∧
      inwardHalfspaces normal offset ⊆ Metric.closedBall (0 : E) (offset / (1 - ε ^ 2 / 2)) := by
  constructor
  · intro x hx i
    have hb := real_inner_le_norm x (normal i)
    rw [hn i, mul_one] at hb
    exact hb.trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hzero : x = 0
    · rw [hzero, norm_zero]
      exact div_nonneg hoffset hgap.le
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hzero
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
    obtain ⟨i, hi⟩ := hcover u hu
    have hsq := (sq_le_sq₀ (norm_nonneg _) hε).mpr hi
    rw [norm_sub_sq_real, hu, hn i] at hsq
    have hlo : 1 - ε ^ 2 / 2 ≤ ⟪u, normal i⟫ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlo hnorm.le
    have heq : ‖x‖ * ⟪u, normal i⟫ = ⟪x, normal i⟫ := by
      rw [show u = ‖x‖⁻¹ • x from rfl, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ hnorm.ne', one_mul]
    rw [heq] at hmul
    exact (le_div_iff₀ hgap).mpr (hmul.trans (hx i))

end QatlibQuantumEntanglement.Papers.ApproxWit24
