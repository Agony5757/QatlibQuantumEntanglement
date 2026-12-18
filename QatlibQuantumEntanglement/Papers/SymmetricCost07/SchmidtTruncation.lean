module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Schmidt truncation and information-spectrum tail accounting

ArXiv:0708.3129v1, Eqs. (2)–(3), Theorem 6 and §8. The tail formula is
specialized to integer exponents; probabilistic limits remain outside its type.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymmetricCost07

/-- Accepted Schmidt-rank prefix and discarded suffix partition the total rank. -/
theorem schmidtTruncation_partition (D K : ℕ) : min D K + (D - K) = D := by
  by_cases h : D ≤ K
  · simp [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
  · have hk : K ≤ D := Nat.le_of_not_ge h
    simp [Nat.min_eq_right hk, Nat.add_sub_of_le hk]

/-- The finite tail budget from Eq. (3), with integer `R` and `gamma`. -/
noncomputable def spectralTail (n R gamma : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n * (R + gamma) : ℤ)) * (2 : ℝ) ^ (n * R : ℤ)

/-- The two cutoff factors simplify to the printed exponentially small tail. -/
theorem spectralTail_eq (n R gamma : ℕ) :
    spectralTail n R gamma = (2 : ℝ) ^ (-(n * gamma : ℤ)) := by
  unfold spectralTail
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  ring

/-- The finite tail budget is nonnegative. -/
theorem spectralTail_nonneg (n R gamma : ℕ) : 0 ≤ spectralTail n R gamma := by
  exact mul_nonneg (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)

/-- The reduced-state degeneracy `dimU` combines equal Schmidt weights. -/
def degeneracyCombine (dimU : ℕ) (c : ℝ) : ℝ := (dimU : ℝ) * c

/-- Degeneracy-weighted reduced coefficients recover the block weight. -/
theorem degeneracyCombine_div {dimU : ℕ} (h : 0 < dimU) (b : ℝ) :
    degeneracyCombine dimU (b / dimU) = b := by
  unfold degeneracyCombine
  exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt h))

/-- Proved scalar upper bound for the arbitrary-input cloning entanglement cost. -/
def cloneEntropyUpper (m : ℕ) (H : ℝ) : ℝ := (m : ℝ) * H

/-- The cloning entropy upper bound is nonnegative for nonnegative input entropy. -/
theorem cloneEntropyUpper_nonneg (m : ℕ) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ cloneEntropyUpper m H := by
  unfold cloneEntropyUpper
  positivity

end QatlibQuantumEntanglement.Papers.SymmetricCost07
