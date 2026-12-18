module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rank arithmetic for the distillation matrix inequality

ArXiv:1909.02748v1. The block-matrix proofs of Theorems 4 and 7 remain
outside these elementary rank-product calculations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConjMatrix19

/-- The right side of the Schmidt-rank-K matrix inequality. -/
def rankBound (K r : ℕ) : ℕ := K * r

theorem rankBound_three (r : ℕ) : rankBound 3 r = 3 * r := rfl

theorem rankBound_mono {K r s : ℕ} (h : r ≤ s) : rankBound K r ≤ rankBound K s := by
  exact Nat.mul_le_mul_left K h

theorem rankBound_pos {K r : ℕ} (hK : 0 < K) (hr : 0 < r) : 0 < rankBound K r := by
  exact Nat.mul_pos hK hr

theorem rankBound_zero (_K : ℕ) : rankBound _K 0 = 0 := rfl

theorem rankBound_one (r : ℕ) : rankBound 1 r = r := by
  simp [rankBound]

/-- The two rank-two reduced states give the exact upper product four. -/
theorem rankTwo_pair_product : rankBound 2 2 = 4 := by decide

/-- A rank bound is stable under increasing either factor. -/
theorem rankBound_mul_mono_left {K L r : ℕ} (h : K ≤ L) : rankBound K r ≤ rankBound L r := by
  exact Nat.mul_le_mul_right r h

/-- The arbitrary-K general conjecture is not inferred from this finite arithmetic. -/
theorem rankBound_three_succ (r : ℕ) : rankBound 3 r ≤ rankBound 3 (r + 1) := by
  exact rankBound_mono (Nat.le_succ r)

end QatlibQuantumEntanglement.Papers.ConjMatrix19
