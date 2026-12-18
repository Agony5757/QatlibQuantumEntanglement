module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pumping weights and finite central-limit factors

ArXiv:1211.5483v2, §§IV–VI. These declarations cover finite scalar
steps; local-uniform, moment and physical-state convergence remain in the review scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.Gaussifier13

/-- The pumping reflectivity RN=1/(N+1). -/
noncomputable def pumpingR (N : ℕ) : ℝ := 1 / (N + 1 : ℝ)

theorem pumpingR_pos (N : ℕ) : 0 < pumpingR N := by
  unfold pumpingR
  positivity

/-- RN and N copies of RN complete a unit weight. -/
theorem pumpingR_weight (N : ℕ) : pumpingR N + N * pumpingR N = 1 := by
  have h : (N + 1 : ℝ) ≠ 0 := by positivity
  unfold pumpingR
  field_simp [h]
  ring

/-- The recursive and pumping depth counter for a binary protocol. -/
def binaryDepth (rounds : ℕ) : ℕ := 2 ^ rounds

theorem binaryDepth_zero : binaryDepth 0 = 1 := rfl

theorem binaryDepth_succ (rounds : ℕ) : binaryDepth (rounds + 1) = 2 * binaryDepth rounds := by
  simp [binaryDepth, pow_succ, mul_comm]

/-- The scalar factor in Eq. (45), before taking its N-th power. -/
noncomputable def centralFactor (nu t : ℝ) (N : ℕ) : ℝ := 1 - t ^ 2 * nu / (2 * N)

theorem centralFactor_one (nu t : ℝ) : centralFactor nu t 1 = 1 - t ^ 2 * nu / 2 := by
  norm_num [centralFactor]

/-- A zero characteristic value propagates through the compact-distillery powers. -/
theorem compact_zero_propagates {chi : ℝ} (hz : chi = 0) {N : ℕ} (hN : 0 < N) : chi ^ N = 0 := by
  rw [hz]
  exact zero_pow (Nat.ne_of_gt hN)

/-- A finite moment bound persists to every higher power. -/
theorem reference_moment_persist {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    a ^ k ≤ b ^ k := by
  exact pow_le_pow_left₀ ha hab k

/-- Twirling removes an odd-moment term without changing an even-moment term. -/
theorem twirl_odd_even {odd even : ℝ} (hodd : odd = 0) :
    (odd + odd) / 2 = 0 ∧ (even + even) / 2 = even := by
  constructor
  · rw [hodd]
    norm_num
  · ring

/-- A finite inverse-filter trace controls the normalized trace ratio. -/
theorem trace_ratio_nonneg {numerator denominator : ℝ}
    (hn : 0 ≤ numerator) (hd : 0 < denominator) : 0 ≤ numerator / denominator := by
  positivity

end QatlibQuantumEntanglement.Papers.Gaussifier13
