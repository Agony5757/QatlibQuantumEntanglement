module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Postselection normalization and finite repetition

ArXiv:2212.11015v2, §III and Lemma 1 in §IV A. These scalar identities isolate
postselection conditioning and independent retries; they do not assert the
paper's equivalence of the seven distillability definitions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SevenBound22

/-- Accepted conditional weight after postselection on positive success probability. -/
noncomputable def conditionalWeight (weight success : ℝ) : ℝ := weight / success

/-- Conditioning removes the success denominator exactly. -/
theorem conditionalWeight_mul_success {weight success : ℝ} (hs : success ≠ 0) :
    conditionalWeight weight success * success = weight := by
  exact div_mul_cancel₀ _ hs

/-- An accepted weight bounded by total success has conditional weight at most one. -/
theorem conditionalWeight_le_one {weight success : ℝ}
    (hw : weight ≤ success) (hs : 0 < success) : conditionalWeight weight success ≤ 1 := by
  exact (div_le_one hs).mpr hw

/-- Success after `n` independent attempts, each succeeding with probability `p`. -/
noncomputable def retrySuccess (p : ℝ) (n : ℕ) : ℝ := 1 - (1 - p) ^ n

/-- The success and all-failure weights are complementary. -/
theorem retrySuccess_add_failure (p : ℝ) (n : ℕ) :
    retrySuccess p n + (1 - p) ^ n = 1 := by
  unfold retrySuccess
  ring

/-- Zero attempts never succeed. -/
theorem retrySuccess_zero (p : ℝ) : retrySuccess p 0 = 0 := by
  unfold retrySuccess
  ring

/-- One attempt succeeds with its original probability. -/
theorem retrySuccess_one (p : ℝ) : retrySuccess p 1 = p := by
  unfold retrySuccess
  ring

/-- One more attempt adds the first-success weight on the previous failure branch. -/
theorem retrySuccess_succ (p : ℝ) (n : ℕ) :
    retrySuccess p (n + 1) = retrySuccess p n + (1 - p) ^ n * p := by
  unfold retrySuccess
  rw [pow_succ]
  ring

/-- Repetition success is nonnegative for a probability parameter. -/
theorem retrySuccess_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ retrySuccess p n := by
  unfold retrySuccess
  have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) _
  have hle : (1 - p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

/-- Repetition success is at most one for a probability parameter. -/
theorem retrySuccess_le_one {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    retrySuccess p n ≤ 1 := by
  unfold retrySuccess
  have hpow : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) _
  linarith

/-- A positive per-attempt probability gives positive success after at least one attempt. -/
theorem retrySuccess_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    0 < retrySuccess p (n + 1) := by
  unfold retrySuccess
  have hpow : (1 - p) ^ (n + 1) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero n)
  linarith

end QatlibQuantumEntanglement.Papers.SevenBound22
