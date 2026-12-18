module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite certificates around Rains nonadditivity and the support SDP

ArXiv:1605.00348v4, Theorems 1–3 and Proposition 4. Decimal values are
checked as printed values; the SDP itself and relative-entropy proof are not reconstructed here.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RainsNonad17

/-- Trace of the printed closest-separable-state diagonal. -/
noncomputable def sigmaTrace (r : ℝ) : ℝ := 1 / 4 + 1 / 8 + r + (5 / 8 - r)

/-- Trace of the constructed ρr before its off-diagonal term, which has zero trace. -/
noncomputable def rhoTrace (x : ℝ) : ℝ := 1 / 8 + x + (7 - 8 * x) / 8

theorem sigmaTrace_normalized (r : ℝ) : sigmaTrace r = 1 := by
  unfold sigmaTrace
  ring

theorem rhoTrace_normalized (x : ℝ) : rhoTrace x = 1 := by
  unfold rhoTrace
  ring

/-- The exact decimal gap printed between twice R and the two-copy upper estimate. -/
theorem reported_gap_exact :
    2 * (0.3891999 : ℝ) - 0.7683307 = 0.0100691 := by norm_num

theorem reported_two_copy_gap : (0.7683307 : ℝ) < 2 * 0.3891999 := by norm_num

/-- Regularizing the strict two-copy numerical gap preserves the strict inequality. -/
theorem asymptotic_strict_of_two_copy {r r2 : ℝ} (h : r2 < 2 * r) : r2 / 2 < r := by
  linarith

/-- The scalar EM quantity −log M. -/
noncomputable def em (m : ℝ) : ℝ := -Real.log m

/-- Multiplicativity of M gives the logarithmic additivity step for EM. -/
theorem em_mul {m n : ℝ} (hm : 0 < m) (hn : 0 < n) : em (m * n) = em m + em n := by
  unfold em
  rw [Real.log_mul (ne_of_gt hm) (ne_of_gt hn)]
  ring

theorem em_one : em 1 = 0 := by
  norm_num [em]

/-- The α≤1/5 inequality used to identify the largest support-PT eigenvalue. -/
theorem supportThreshold {alpha : ℝ} (ha0 : 0 < alpha) (ha : alpha ≤ 1 / 5) :
    2 * Real.sqrt (alpha * (1 - alpha)) ≤ 1 - alpha := by
  have hprod : 0 ≤ alpha * (1 - alpha) := mul_nonneg ha0.le (by linarith)
  have hright : 0 ≤ 1 - alpha := by linarith
  have hfactor : 0 ≤ (1 - alpha) * (1 - 5 * alpha) := mul_nonneg hright (by linarith)
  have hs := Real.sq_sqrt hprod
  by_contra! h
  have hsquare := mul_self_lt_mul_self hright h
  nlinarith

/-- Equality holds at the endpoint α=1/5. -/
theorem supportThreshold_eq_fifth :
    2 * Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 1 - 1 / 5 := by
  have hs : Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
    rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

/-- Determinant of the 01/10 block of the printed σr. -/
noncomputable def sigmaDeterminant (r : ℝ) : ℝ := r * (5 / 8 - r) - 1 / 32

theorem sigmaDeterminant_upper :
    sigmaDeterminant ((5 + Real.sqrt 17) / 16) = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  unfold sigmaDeterminant
  nlinarith

theorem sigmaDeterminant_lower :
    sigmaDeterminant ((5 - Real.sqrt 17) / 16) = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  unfold sigmaDeterminant
  nlinarith

end QatlibQuantumEntanglement.Papers.RainsNonad17
