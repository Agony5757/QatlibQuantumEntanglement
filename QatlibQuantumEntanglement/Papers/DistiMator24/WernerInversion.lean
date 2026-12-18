module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Werner inversion and estimation-resource arithmetic

ArXiv:2406.13937v2, Eqs. (2)–(15). SPAM/gate-noise propagation and numerical
simulations remain separate from these exact scalar identities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DistiMator24

/-- Success probability of Distillation-(a) on two Werner inputs. -/
noncomputable def wernerSuccess (w : ℝ) : ℝ := (2 - 2 * w + w ^ 2) / 4

theorem wernerSuccess_eq_square (w : ℝ) : wernerSuccess w = (1 + (1 - w) ^ 2) / 4 := by
  unfold wernerSuccess
  ring

theorem wernerSuccess_pos (w : ℝ) : 0 < wernerSuccess w := by
  rw [wernerSuccess_eq_square]
  positivity

theorem wernerSuccess_zero : wernerSuccess 0 = 1 / 2 := by
  norm_num [wernerSuccess]

theorem wernerSuccess_one : wernerSuccess 1 = 1 / 4 := by
  norm_num [wernerSuccess]

theorem wernerSuccess_strictAnti {w1 w2 : ℝ} (h : w1 < w2) (h1 : w2 ≤ 1) :
    wernerSuccess w2 < wernerSuccess w1 := by
  unfold wernerSuccess
  nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 2 - w1 - w2)]

/-- Eq. (4) follows by taking the nonnegative square root. -/
theorem wernerSuccess_square (w : ℝ) : 4 * wernerSuccess w - 1 = (1 - w) ^ 2 := by
  unfold wernerSuccess
  ring

theorem wernerEstimate_eq {w : ℝ} (hw : w ≤ 1) :
    1 - Real.sqrt (4 * wernerSuccess w - 1) = w := by
  rw [wernerSuccess_square, Real.sqrt_sq (by linarith : 0 ≤ 1 - w)]
  ring

/-- Three Bell-diagonal parameters are free after normalization. -/
theorem bellDiagonal_normalization {q1 q2 q3 q4 : ℝ} :
    q1 + q2 + q3 + q4 = 1 ↔ q1 = 1 - q2 - q3 - q4 := by
  constructor <;> intro h <;> linarith

/-- Total error budget across the three protocols. -/
noncomputable def totalErrorBudget (e1 e2 e3 : ℝ) : ℝ := e1 + e2 + e3

theorem totalErrorBudget_nonneg {e1 e2 e3 : ℝ}
    (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h3 : 0 ≤ e3) : 0 ≤ totalErrorBudget e1 e2 e3 := by
  unfold totalErrorBudget
  positivity

/-- Consumption and retention split the two input pairs exactly. -/
theorem consumed_retained_split (N : ℕ) (p : ℝ) :
    (2 - p) * N + N * p = 2 * N := by ring

theorem consumed_nonneg {N : ℕ} {p : ℝ} (hp : p ≤ 2) : 0 ≤ (2 - p) * N := by
  positivity

theorem retained_nonneg {N : ℕ} {p : ℝ} (hp : 0 ≤ p) : 0 ≤ N * p := by
  positivity

end QatlibQuantumEntanglement.Papers.DistiMator24
