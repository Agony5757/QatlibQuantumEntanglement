module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent double-error and acceptance probabilities

ArXiv:2408.15936v1, Proposition 7 and Appendix B: conditional error bounds are obtained by
comparing multi-error weight with the zero-error acceptance weight.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConstantRate24

/-- Probability of no error in `n` independent positions. -/
def noErrorProbability (n : ℕ) (p : ℝ) : ℝ := (1 - p) ^ n

/-- Probability of exactly two errors in `n` independent positions. -/
def doubleErrorProbability (n : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose n 2 : ℝ) * p ^ 2 * (1 - p) ^ (n - 2)

/-- The exactly-two-error to zero-error probability ratio. -/
noncomputable def doubleErrorRatio (n : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose n 2 : ℝ) * (p / (1 - p)) ^ 2

/-- Independent exactly-two-error weight normalized by zero-error weight has the closed ratio. -/
theorem doubleError_div_noError {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ≠ 1) :
    doubleErrorProbability n p / noErrorProbability n p = doubleErrorRatio n p := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hpow : (1 - p) ^ n = (1 - p) ^ 2 * (1 - p) ^ (n - 2) := by
    rw [← pow_add]
    congr
    omega
  unfold doubleErrorProbability noErrorProbability doubleErrorRatio
  rw [hpow]
  field_simp

/-- The closed ratio is nonnegative for nontrivial noise below one. -/
theorem doubleErrorRatio_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ doubleErrorRatio n p := by
  unfold doubleErrorRatio
  have hratio : 0 ≤ p / (1 - p) := div_nonneg hp0 (sub_pos.mpr hp1).le
  positivity

/-- No noise gives zero double-error ratio. -/
theorem doubleErrorRatio_at_zero (n : ℕ) : doubleErrorRatio n 0 = 0 := by
  simp [doubleErrorRatio]

end QatlibQuantumEntanglement.Papers.ConstantRate24
