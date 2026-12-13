module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quadratic bias condition for the binary CHSH bound

Dahlsten, Lercher, and Renner, arXiv:1108.4549v2, the two-bit reduction
used with the generalized data-processing condition.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DataTsirel11

/-- The first success bias of the binary retrieval game. -/
noncomputable def firstBias (E : Bool → Bool → ℝ) : ℝ :=
  (E false false + E true false)/2

/-- The second success bias uses the opposite sign on the last column entry. -/
noncomputable def secondBias (E : Bool → Bool → ℝ) : ℝ :=
  (E false true - E true true)/2

/-- The CHSH score is twice the sum of the two biases. -/
theorem score_eq_biases (E : Bool → Bool → ℝ) :
    E false false + E false true + E true false - E true true =
      2 * (firstBias E + secondBias E) := by
  unfold firstBias secondBias
  ring

/-- The quadratic information-bias condition suffices for the absolute
Tsirelson bound in the binary retrieval model. -/
theorem tsirelson_of_bias_disk (E : Bool → Bool → ℝ)
    (h : firstBias E ^ 2 + secondBias E ^ 2 ≤ 1) :
    |E false false + E false true + E true false - E true true| ≤ 2 * Real.sqrt 2 := by
  rw [score_eq_biases, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sq_le_sq₀ (abs_nonneg _) hp).mp
  rw [sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sq_nonneg (firstBias E - secondBias E)]

/-- A score above the Tsirelson bound violates the quadratic bias
condition. -/
theorem biases_exceed_disk (E : Bool → Bool → ℝ)
    (h : 2 * Real.sqrt 2 < |E false false + E false true + E true false - E true true|) :
    1 < firstBias E ^ 2 + secondBias E ^ 2 :=
  lt_of_not_ge (fun h' => (not_lt_of_ge (tsirelson_of_bias_disk E h')) h)

end QatlibQuantumEntanglement.Papers.DataTsirel11
