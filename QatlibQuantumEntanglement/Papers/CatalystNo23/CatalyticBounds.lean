module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar consequences of catalytic relative-entropy bounds

ArXiv:2305.03489v3, Proposition 2 and Theorem 1. The quantum
relative-entropy, PPT and operational transformation hypotheses remain explicit in the types.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CatalystNo23

/-- A nonnegative rate with a zero upper bound is zero. -/
theorem rate_eq_zero_of_upper_zero {rate upper : ℝ}
    (hrate : 0 ≤ rate) (hbound : rate ≤ upper) (hupper : upper = 0) : rate = 0 := by
  linarith

/-- A nonnegative regularized upper bound is zero when every finite-copy value vanishes. -/
theorem normalized_entropy_eq_zero {copyValue : ℕ → ℝ} (hzero : ∀ n, copyValue n = 0)
    (n : ℕ) : copyValue n / (n + 1 : ℝ) = 0 := by
  rw [hzero]
  norm_num

/-- Nonnegativity survives division by a positive copy count. -/
theorem normalized_entropy_nonneg {copyValue : ℕ → ℝ} {n : ℕ}
    (hnonneg : 0 ≤ copyValue n) : 0 ≤ copyValue n / (n + 1 : ℝ) := by
  positivity

/-- The last elimination step in the catalytic rate comparison. -/
theorem catalyst_terms_cancel {rate input catalyst : ℝ}
    (h : rate + catalyst ≤ input + catalyst) : rate ≤ input := by
  linarith

/-- Nonnegativity transfers from the regularized bound to the unregularized one. -/
theorem upper_nonneg_of_le {regularized single : ℝ}
    (h : regularized ≤ single) (hnonneg : 0 ≤ regularized) : 0 ≤ single := by
  linarith

/-- A positive lower bound certifies positive catalytic entanglement cost. -/
theorem cost_pos_of_lower_pos {cost lower : ℝ}
    (h : lower ≤ cost) (hlower : 0 < lower) : 0 < cost := by
  linarith

/-- Distillation at zero with positive cost gives strict irreversibility. -/
theorem irreversible_gap {rate cost : ℝ}
    (hrate : rate = 0) (hcost : 0 < cost) : rate < cost := by
  linarith

end QatlibQuantumEntanglement.Papers.CatalystNo23
