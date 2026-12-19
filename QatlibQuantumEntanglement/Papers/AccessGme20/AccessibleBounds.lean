module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar fidelity bounds, the clipped-ensemble repair and the GHZ-table convention

ArXiv:1810.07492v2, Theorems 1–7 and Table I. The clipped per-component fidelities satisfy an
inequality, not the equality printed in the last step of Eqs. (26), (31) and (34). The six-photon
row is evaluated both with the table's `m₀=8` and with the GHZ Schmidt rank `m₀=2`.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.AccessGme20

/-- Renormalized fidelity with the lower cutoff one. -/
noncomputable def renormalized (f scale : ℝ) : ℝ := max (f / scale) 1

/-- The function `γ_m` in Theorems 4 and 6. -/
noncomputable def gamma (m s : ℝ) : ℝ :=
  (Real.sqrt s + Real.sqrt ((m - 1) * (m - s))) ^ 2 / m ^ 2

/-- Concurrence prefactor and lower bound in Theorem 2. -/
noncomputable def concurrenceBound (m s : ℝ) : ℝ :=
  Real.sqrt (2 / (m * (m - 1))) * (s - 1)

theorem concurrenceBound_two (s : ℝ) : concurrenceBound 2 s = s - 1 := by
  norm_num [concurrenceBound]

theorem gamma_one {m : ℝ} (hm : 1 ≤ m) : gamma m 1 = 1 := by
  unfold gamma
  rw [Real.sqrt_one]
  have h : (m - 1) * (m - 1) = (m - 1) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]
  have hm0 : m ≠ 0 := by linarith
  field_simp
  ring

theorem gamma_at_m {m : ℝ} (hm : 0 ≤ m) : gamma m m = 1 / m := by
  unfold gamma
  simp only [sub_self, mul_zero, Real.sqrt_zero, add_zero]
  rw [show Real.sqrt m ^ 2 = m by exact Real.sq_sqrt hm]
  by_cases hm0 : m = 0
  · simp [hm0]
  · field_simp

theorem gamma_nonneg {m : ℝ} (hm : 0 < m) (s : ℝ) : 0 ≤ gamma m s := by
  unfold gamma
  positivity

/-- Convexity of `max{x,1}` for a two-point ensemble. -/
theorem clipped_two_point_average {p x y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    max (p * x + (1 - p) * y) 1 ≤ p * max x 1 + (1 - p) * max y 1 := by
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 1) hp0)
      (mul_le_mul_of_nonneg_left (le_max_left y 1) (by linarith))
  · have hx : (1 : ℝ) ≤ max x 1 := le_max_right x 1
    have hy : (1 : ℝ) ≤ max y 1 := le_max_right y 1
    nlinarith

/-- Exact counterexample to the printed equality between the clipped average and its cutoff. -/
theorem clipped_average_counterexample :
    max ((1 / 2 : ℝ) * (3 / 2) + (1 - 1 / 2) * (1 / 2)) 1 = 1 ∧
      (1 / 2 : ℝ) * max (3 / 2) 1 + (1 - 1 / 2) * max (1 / 2) 1 = 5 / 4 := by
  norm_num

/-- Correct final inequality for the clipped-ensemble proof: monotonicity supplies the remaining
step after convexity. -/
theorem repaired_clipped_step {g : ℝ → ℝ} {d avg : ℝ} (_hd : d ≤ avg) (hg : g avg ≤ g d) :
    1 - g d ≤ 1 - g avg := by
  linarith

/-- The clipped average is strictly above the raw clipped value in the two-point example. -/
theorem clipped_equality_fails :
    max ((1 / 2 : ℝ) * (3 / 2) + (1 - 1 / 2) * (1 / 2)) 1 <
      (1 / 2 : ℝ) * max (3 / 2) 1 + (1 - 1 / 2) * max (1 / 2) 1 := by
  norm_num

/-- CREN and l1-coherence bounds accept any lower bound on the measured fidelity. -/
theorem renormalized_mono_of_fidelity_le {fl fh scale : ℝ} (h : fl ≤ fh) (hs : 0 < scale) :
    renormalized fl scale ≤ renormalized fh scale := by
  unfold renormalized
  exact max_le_max (div_le_div_of_nonneg_right h hs.le) le_rfl

theorem cren_bound_mono_of_fidelity_le {fl fh scale : ℝ} (h : fl ≤ fh) (hs : 0 < scale) :
    renormalized fl scale - 1 ≤ renormalized fh scale - 1 := by
  exact sub_le_sub_right (renormalized_mono_of_fidelity_le h hs) 1

/-- The GHZ-diagonal form `max{2F−1,0}`. -/
def ghzDiagonalBound (f : ℝ) : ℝ := max (2 * f - 1) 0

theorem ghzDiagonalBound_at_half : ghzDiagonalBound (1 / 2) = 0 := by
  norm_num [ghzDiagonalBound]

theorem ghzDiagonalBound_at_one : ghzDiagonalBound 1 = 1 := by
  norm_num [ghzDiagonalBound]

theorem ghzDiagonalBound_example : ghzDiagonalBound (710 / 1000) = 420 / 1000 := by
  norm_num [ghzDiagonalBound]

/-- Exact expression for the six-photon table value using `m₀=8`. -/
theorem table_six_concurrence_table_m : concurrenceBound 8 (71 / 50) =
    (21 / 50) * Real.sqrt (1 / 28) := by
  norm_num [concurrenceBound]
  ring

/-- The same fidelity with the actual GHZ Schmidt rank `m₀=2` gives `21/50`. -/
theorem table_six_concurrence_actual_rank : concurrenceBound 2 (71 / 50) = 21 / 50 := by
  norm_num [concurrenceBound]

/-- Certified decimal interval for the printed `0.0794` value. -/
theorem table_six_concurrence_printed_interval :
    793 / 10000 < concurrenceBound 8 (71 / 50) ∧
      concurrenceBound 8 (71 / 50) < 795 / 10000 := by
  rw [table_six_concurrence_table_m]
  have hlo : (1889 : ℝ) / 10000 < Real.sqrt (1 / 28) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt (1 / 28) < (1890 : ℝ) / 10000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  constructor <;> nlinarith

/-- The table's weaker value is below the actual-rank lower bound. -/
theorem table_six_concurrence_weaker :
    concurrenceBound 8 (71 / 50) < concurrenceBound 2 (71 / 50) := by
  rw [table_six_concurrence_actual_rank]
  have h := table_six_concurrence_printed_interval.2
  norm_num at h ⊢
  linarith

/-- At `m=2,D=2` the second branch has zero numerator and zero denominator. -/
theorem formation_qubit_second_branch_zero_over_zero :
    (2 - 2 : ℝ) * Real.logb 2 (2 - 1) = 0 ∧ (2 - 2 : ℝ) = 0 := by
  simp

end QatlibQuantumEntanglement.Papers.AccessGme20
