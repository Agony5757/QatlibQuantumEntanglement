module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-state m-distillation norm duality and Schmidt overlap bounds

ArXiv:1906.01648v2, §3.2, Eq. (44) and Theorem 14: weak duality for the `m`-distillation norm
`‖x‖_{[m]} = min_{x = y + z} (‖y‖₁ + √m ‖z‖₂) = max { |⟨x|w⟩| : ‖w‖_∞ ≤ 1, ‖w‖₂ ≤ √m }`
and exact fidelity bounds for maximally entangled pure states.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OneShotDist19

/-- Finite-dimensional real Cauchy–Schwarz inequality for `Fin d`. -/
theorem fin_cauchy_schwarz {d : ℕ} (z w : Fin d → ℝ) :
    |∑ i, z i * w i| ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have hz : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hw : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul hz, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z w

/-- Eq. (44) weak duality of the `m`-distillation norm: for every decomposition `x = y + z` and
every dual witness `w` with `‖w‖_∞ ≤ 1` and `∑ w_i² ≤ m`,
`|∑ x_i w_i| ≤ ∑ |y_i| + √m · √(∑ z_i²)`. -/
theorem distillation_norm_weak_duality {d : ℕ} (x y z w : Fin d → ℝ) (m : ℝ)
    (hsplit : ∀ i, x i = y i + z i) (hinf : ∀ i, |w i| ≤ 1)
    (hl2 : ∑ i, w i ^ 2 ≤ m) :
    |∑ i, x i * w i| ≤ (∑ i, |y i|) + Real.sqrt m * Real.sqrt (∑ i, z i ^ 2) := by
  have hsum : ∑ i, x i * w i = (∑ i, y i * w i) + (∑ i, z i * w i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit i, add_mul]
  have hy : |∑ i, y i * w i| ≤ ∑ i, |y i| := by
    calc
      |∑ i, y i * w i| ≤ ∑ i, |y i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        nlinarith [abs_nonneg (y i), hinf i]
  have hcs : |∑ i, z i * w i| ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt (∑ i, w i ^ 2) :=
    fin_cauchy_schwarz z w
  have hw : Real.sqrt (∑ i, w i ^ 2) ≤ Real.sqrt m := Real.sqrt_le_sqrt hl2
  have hz : |∑ i, z i * w i| ≤ Real.sqrt m * Real.sqrt (∑ i, z i ^ 2) := by
    calc
      |∑ i, z i * w i| ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i, z i ^ 2) * Real.sqrt m :=
        mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)
      _ = Real.sqrt m * Real.sqrt (∑ i, z i ^ 2) := mul_comm _ _
  calc
    |∑ i, x i * w i| = |(∑ i, y i * w i) + (∑ i, z i * w i)| := by rw [hsum]
    _ ≤ |∑ i, y i * w i| + |∑ i, z i * w i| := abs_add_le _ _
    _ ≤ (∑ i, |y i|) + Real.sqrt m * Real.sqrt (∑ i, z i ^ 2) := add_le_add hy hz

/-- Normalization bound (Theorem 14): for any unit-norm Schmidt vector `x` (`∑ x_i² = 1`) and
dual witness `w` with `‖w‖_∞ ≤ 1`, `∑ w_i² ≤ m`, the overlap squared satisfies
`(∑ x_i w_i)² / m ≤ 1`. -/
theorem pure_fidelity_le_one {d : ℕ} (x w : Fin d → ℝ) (m : ℝ) (hm : 0 < m)
    (hx : ∑ i, x i ^ 2 = 1) (hinf : ∀ i, |w i| ≤ 1) (hl2 : ∑ i, w i ^ 2 ≤ m) :
    (∑ i, x i * w i) ^ 2 / m ≤ 1 := by
  have h := distillation_norm_weak_duality x (fun _ => 0) x w m (fun i => by simp) hinf hl2
  simp only [abs_zero, Finset.sum_const_zero, zero_add, hx, Real.sqrt_one, mul_one] at h
  rw [div_le_one hm]
  have hsq : (∑ i, x i * w i) ^ 2 ≤ (Real.sqrt m) ^ 2 := by
    nlinarith [abs_nonneg (∑ i, x i * w i), Real.sqrt_nonneg m, sq_abs (∑ i, x i * w i)]
  rwa [Real.sq_sqrt hm.le] at hsq

/-- Exact value for a `d`-dimensional maximally entangled state `x_i = 1 / √d` when `0 < m ≤ d`:
choosing `w_i = √(m / d)` is dual feasible and attains fidelity `(∑ x_i w_i)² / m = 1`. -/
theorem max_ent_exact_distill {d : ℕ} (hd : 0 < d) (m : ℝ) (hm0 : 0 < m) (hmd : m ≤ d) :
    let x : Fin d → ℝ := fun _ => 1 / Real.sqrt d
    let w : Fin d → ℝ := fun _ => Real.sqrt (m / d)
    (∀ i, |w i| ≤ 1) ∧ (∑ i, w i ^ 2 ≤ m) ∧ (∑ i, x i * w i) ^ 2 / m = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmd1 : m / d ≤ 1 := (div_le_one hd_pos).mpr hmd
  refine ⟨?_, ?_, ?_⟩
  · intro _
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact hmd1
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sq_sqrt (div_nonneg hm0.le hd_pos.le)]
    rw [mul_div_cancel₀ _ (ne_of_gt hd_pos)]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_div hm0.le]
    have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
    have hsqm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
    have hsd : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    field_simp [hsd, ne_of_gt hm0]
    rw [hsqm, show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, hsqd]

end QatlibQuantumEntanglement.Papers.OneShotDist19
