module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identity coefficient in the large-parameter witness

arXiv:2002.00646v2, Eqs. (18)–(19) and (24)–(27).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EnhRealign20

open Filter
open scoped Topology

private theorem div_square_tendsto_zero (a : ℝ) :
    Tendsto (fun r : ℝ => a / r ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa only [div_eq_mul_inv, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), inv_pow] using
    (tendsto_const_nhds (x := a)).mul (hinv.pow 2)

/-- The rotation of the identity entry contributes η²/2 in the scaled
large-parameter limit. -/
theorem tilt_tendsto (η : ℝ) :
    Tendsto (fun r : ℝ => r ^ 2 * (1 - Real.sqrt (1 - η ^ 2 / r ^ 2)))
      atTop (𝓝 (η ^ 2 / 2)) := by
  have hinside : Tendsto (fun r : ℝ => 1 - η ^ 2 / r ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (div_square_tendsto_zero (η ^ 2))
  have hs : Tendsto (fun r : ℝ => Real.sqrt (1 - η ^ 2 / r ^ 2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hinside
  have hlimit : Tendsto (fun r : ℝ => η ^ 2 / (1 + Real.sqrt (1 - η ^ 2 / r ^ 2)))
      atTop (𝓝 (η ^ 2 / 2)) := by
    simpa only [one_add_one_eq_two, Pi.div_def] using
      (tendsto_const_nhds (x := η ^ 2)).div ((tendsto_const_nhds (x := (1 : ℝ))).add hs)
        (by norm_num : (1 : ℝ) + 1 ≠ 0)
  apply hlimit.congr'
  filter_upwards [eventually_ge_atTop (|η| + 1)] with r hr
  have hrpos : 0 < r := by linarith [abs_nonneg η]
  have hsq : η ^ 2 ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg η) (by linarith : |η| ≤ r) 2
    simpa only [sq_abs] using h
  have hrad : 0 ≤ 1 - η ^ 2 / r ^ 2 := by
    exact sub_nonneg.mpr ((div_le_iff₀ (sq_pos_of_pos hrpos)).mpr (by simpa only [one_mul] using hsq))
  have hden : 1 + Real.sqrt (1 - η ^ 2 / r ^ 2) ≠ 0 := by positivity
  symm
  apply (eq_div_iff hden).mpr
  calc
    _ = r ^ 2 * (1 - Real.sqrt (1 - η ^ 2 / r ^ 2) ^ 2) := by ring
    _ = η ^ 2 := by
      rw [Real.sq_sqrt hrad]
      field_simp
      ring

end QatlibQuantumEntanglement.Papers.EnhRealign20
