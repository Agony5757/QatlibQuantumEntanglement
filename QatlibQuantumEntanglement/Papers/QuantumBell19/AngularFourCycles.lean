module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith

/-!
# Necessary angular cycle constraints for bipartite correlations

Thinh, arXiv:1909.05472v1, §III, Tsirelson vector data and four-cycle
angular inequalities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QuantumBell19

open InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector correlation equals the cosine of the angular coordinate
when both measurement vectors are unit. -/
theorem cosine_coordinate (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (angle x y) = inner ℝ x y := by
  rw [cos_angle, hx, hy, one_mul, div_one]

/-- Three edges of the bipartite four-cycle bound the remaining edge. -/
theorem angle_cycle_lower (u v x y : V) :
    0 ≤ angle u y + angle v x + angle v y - angle u x := by
  have h₁ := angle_le_angle_add_angle u y x
  have h₂ := angle_le_angle_add_angle y v x
  rw [angle_comm y v] at h₂
  linarith

/-- Flipping one measurement direction gives the complementary
four-cycle upper bound of two π. -/
theorem angle_cycle_upper (u v x y : V) :
    angle u y + angle v x + angle v y - angle u x ≤ 2 * Real.pi := by
  have h := angle_cycle_lower u (-v) y x
  rw [angle_neg_left, angle_neg_left] at h
  linarith

/-- Four unit vector pairs give the displayed cosine coordinates and
both inequalities for the chosen angular cycle orientation. -/
theorem four_cycle_certificate (u v x y : V)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (angle u x) = inner ℝ u x ∧ Real.cos (angle u y) = inner ℝ u y ∧
    Real.cos (angle v x) = inner ℝ v x ∧ Real.cos (angle v y) = inner ℝ v y ∧
    0 ≤ angle u y + angle v x + angle v y - angle u x ∧
    angle u y + angle v x + angle v y - angle u x ≤ 2 * Real.pi :=
  ⟨cosine_coordinate u x hu hx, cosine_coordinate u y hu hy,
    cosine_coordinate v x hv hx, cosine_coordinate v y hv hy,
    angle_cycle_lower u v x y, angle_cycle_upper u v x y⟩

end QatlibQuantumEntanglement.Papers.QuantumBell19
