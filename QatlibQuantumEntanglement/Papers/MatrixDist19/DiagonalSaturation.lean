module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diagonal saturation calculation for the matrix distillation bound

ArXiv:1908.02428v2, Eqs. (16)–(19). The formulas below preserve the paper's
squared-singular-value and 1/d normalization conventions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MatrixDist19

/-- The normalization parameter in Eq. (18). -/
noncomputable def beta (d : ℝ) : ℝ := 1 / (d * Real.sqrt (6 * d - 8))

/-- Squared Frobenius norm of diag(2(d−1)β,−2β,...). -/
noncomputable def aEnergy (d : ℝ) : ℝ := 4 * d * (d - 1) * beta d ^ 2

/-- Squared Frobenius norm of diag((d−2)β,(d−2)β,−2β,...). -/
noncomputable def bEnergy (d : ℝ) : ℝ := 2 * d * (d - 2) * beta d ^ 2

/-- The common value at the first row paired with either of the first two B entries. -/
noncomputable def leadingDiagonal (d : ℝ) : ℝ := (3 * d - 4) * beta d

theorem beta_pos {d : ℝ} (hd : 4 ≤ d) : 0 < beta d := by
  unfold beta
  have hr : 0 < 6 * d - 8 := by linarith
  positivity

theorem traceA_eq_zero (d : ℝ) :
    2 * (d - 1) * beta d + (d - 1) * (-2 * beta d) = 0 := by
  ring

theorem traceB_eq_zero (d : ℝ) :
    2 * ((d - 2) * beta d) + (d - 2) * (-2 * beta d) = 0 := by
  ring

theorem beta_sq {d : ℝ} (hd : 4 ≤ d) :
    beta d ^ 2 = 1 / (d ^ 2 * (6 * d - 8)) := by
  have hr : 0 ≤ 6 * d - 8 := by linarith
  rw [beta, div_pow, one_pow, mul_pow, Real.sq_sqrt hr]

/-- The two norm contributions indeed sum to 1/d, not to a singular-value sum. -/
theorem energy_normalized {d : ℝ} (hd : 4 ≤ d) : aEnergy d + bEnergy d = 1 / d := by
  have hd0 : d ≠ 0 := by linarith
  have hr : 6 * d - 8 ≠ 0 := by linarith
  calc
    aEnergy d + bEnergy d = (6 * d - 8) * d * beta d ^ 2 := by
      unfold aEnergy bEnergy
      ring
    _ = (6 * d - 8) * d * (1 / (d ^ 2 * (6 * d - 8))) := by rw [beta_sq hd]
    _ = 1 / d := by
      rw [mul_one_div]
      field_simp [hd0, hr]

/-- Eq. (19) follows from two equal leading diagonal magnitudes. -/
theorem leading_pair_squared_sum {d : ℝ} (hd : 4 ≤ d) :
    leadingDiagonal d ^ 2 + leadingDiagonal d ^ 2 = (3 * d - 4) / d ^ 2 := by
  have hd0 : d ≠ 0 := by linarith
  have hr : 6 * d - 8 ≠ 0 := by linarith
  calc
    leadingDiagonal d ^ 2 + leadingDiagonal d ^ 2 =
        2 * (3 * d - 4) ^ 2 * beta d ^ 2 := by
      unfold leadingDiagonal
      ring
    _ = 2 * (3 * d - 4) ^ 2 * (1 / (d ^ 2 * (6 * d - 8))) := by rw [beta_sq hd]
    _ = (3 * d - 4) * (6 * d - 8) / (d ^ 2 * (6 * d - 8)) := by ring
    _ = (3 * d - 4) / d ^ 2 := by exact mul_div_mul_right (3 * d - 4) (d ^ 2) hr

/-- At d=4 the scale is exactly 1/16. -/
theorem beta_four : beta 4 = 1 / 16 := by
  have hr : Real.sqrt (6 * (4 : ℝ) - 8) = 4 := by
    rw [show 6 * (4 : ℝ) - 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [beta, hr]
  norm_num

/-- At d=4 both leading singular values are 1/2. -/
theorem leadingDiagonal_four : leadingDiagonal 4 = 1 / 2 := by
  rw [leadingDiagonal, beta_four]
  norm_num

/-- The normalized example at d=4 gives 1/2, not an unsquared singular-value sum. -/
theorem leading_pair_four :
    leadingDiagonal 4 ^ 2 + leadingDiagonal 4 ^ 2 = 1 / 2 := by
  rw [leading_pair_squared_sum (by norm_num : (4 : ℝ) ≤ 4)]
  norm_num

end QatlibQuantumEntanglement.Papers.MatrixDist19
