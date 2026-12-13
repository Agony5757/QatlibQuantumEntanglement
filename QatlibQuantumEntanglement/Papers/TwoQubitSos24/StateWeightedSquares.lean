module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-dependent Bell squares and saturation

The state-vector expansion of arXiv:2409.08467v1, Theorem 1,
Eqs. (3)–(6), with the real part of each expectation.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoQubitSos24

open scoped RealInnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

/-- The residual between a unit Alice action and the normalized Bob action. -/
noncomputable def residual (u v : E) : E := u - ‖v‖⁻¹ • v

/-- The individual weighted state square is the norm of the
Bob action minus the real expectation of the two actions. -/
theorem weighted_square (u v : E) (hu : ‖u‖ = 1) (hv : v ≠ 0) :
    (‖v‖ / 2) * ‖residual u v‖ ^ 2 = ‖v‖ - inner ℝ u v := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [residual, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inner_smul_right, hu]
  have hnorm : ‖v‖⁻¹ * ‖v‖ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hnorm]
  field_simp
  ring

/-- Bell expectation in the source's post-action vectors. -/
def expectation (u v : I → E) : ℝ := ∑ x, inner ℝ (u x) (v x)

/-- The score gap is the actual sum of weighted squared residuals. -/
theorem gap_eq_weighted_squares (u v : I → E) (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, v x ≠ 0) :
    (∑ x, ‖v x‖) - expectation u v = ∑ x, (‖v x‖ / 2) * ‖residual (u x) (v x)‖ ^ 2 := by
  simp only [weighted_square _ _ (hu _) (hv _), Finset.sum_sub_distrib, expectation]

/-- Every finite score in the state-vector model is bounded by the
sum of the norms of the Bob action vectors. -/
theorem expectation_le (u v : I → E) (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, v x ≠ 0) :
    expectation u v ≤ ∑ x, ‖v x‖ := by
  apply sub_nonneg.mp
  rw [gap_eq_weighted_squares u v hu hv]
  exact Finset.sum_nonneg fun x _ => by positivity

/-- Equality holds exactly when all the state-vector residuals vanish. -/
theorem expectation_eq_iff (u v : I → E) (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, v x ≠ 0) :
    expectation u v = (∑ x, ‖v x‖) ↔ ∀ x, residual (u x) (v x) = 0 := by
  let w := fun x => (‖v x‖ / 2) * ‖residual (u x) (v x)‖ ^ 2
  have hw : ∀ x, 0 ≤ w x := fun x => by dsimp [w]; positivity
  constructor
  · intro he x
    have hsum : ∑ x, w x = 0 := (gap_eq_weighted_squares u v hu hv).symm.trans (sub_eq_zero.mpr he.symm)
    have hz : w x = 0 := le_antisymm ((Finset.single_le_sum (fun y _ => hw y) (Finset.mem_univ x)).trans_eq hsum) (hw x)
    have hpos : 0 < ‖v x‖ / 2 := half_pos (norm_pos_iff.mpr (hv x))
    have hsq := (mul_eq_zero.mp hz).resolve_left hpos.ne'
    exact norm_eq_zero.mp (by nlinarith only [hsq])
  · intro hz
    have hsum := gap_eq_weighted_squares u v hu hv
    simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      Finset.sum_const_zero] at hsum
    exact (sub_eq_zero.mp hsum).symm

end QatlibQuantumEntanglement.Papers.TwoQubitSos24
