module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repetition-code acceptance and conditional bit error

ArXiv:2410.19334v2, §II C and Protocol 3: independent `N`-bit repetition blocks are accepted on
the all-correct or all-flipped outcomes, and successful entanglement-distillation stages may be
repeated independently until success.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoStageQkd24

/-- Acceptance probability of an independent `N`-bit repetition block. -/
def acceptanceProbability (p : ℝ) (N : ℕ) : ℝ := p ^ N + (1 - p) ^ N

/-- Conditional bit-flip probability in an accepted block. -/
noncomputable def conditionalError (p : ℝ) (N : ℕ) : ℝ := (1 - p) ^ N / acceptanceProbability p N

/-- Acceptance is nonzero whenever the per-bit correctness lies strictly between zero and one. -/
theorem acceptanceProbability_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    0 < acceptanceProbability p N := by
  unfold acceptanceProbability
  exact add_pos (pow_pos hp0 N) (pow_pos (sub_pos.mpr hp1) N)

/-- The conditional error is nonnegative and strictly below one for nontrivial independent noise. -/
theorem conditionalError_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    0 ≤ conditionalError p N ∧ conditionalError p N < 1 := by
  have hden := acceptanceProbability_pos hp0 hp1 N
  have hnum : 0 ≤ (1 - p) ^ N := (pow_pos (sub_pos.mpr hp1) N).le
  refine ⟨div_nonneg hnum hden.le, ?_⟩
  rw [conditionalError, div_lt_one hden]
  have hp : 0 < p ^ N := pow_pos hp0 N
  dsimp [acceptanceProbability]
  linarith

/-- The two-bit acceptance probability exposes the independently discarded mixed branches. -/
theorem acceptanceProbability_two (p : ℝ) :
    acceptanceProbability p 2 = 1 - 2 * p * (1 - p) := by
  unfold acceptanceProbability
  ring

/-- Two-bit repetition strictly reduces the conditional bit error when `1/2 < p < 1`. -/
theorem conditionalError_two_lt {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    conditionalError p 2 < 1 - p := by
  have hp0 : 0 < p := by linarith
  have hden := acceptanceProbability_pos hp0 hp1 2
  rw [conditionalError, div_lt_iff₀ hden]
  have hpos : 0 < (1 - p) * (2 * p - 1) :=
    mul_pos (sub_pos.mpr hp1) (by linarith)
  dsimp [acceptanceProbability]
  nlinarith

/-- Independent repeat-until-success rounds have failure probability `(1-Paccept)^n`. -/
def repeatedFailure (p : ℝ) (N n : ℕ) : ℝ := (1 - acceptanceProbability p N) ^ n

/-- Each accepted output block and all failed trials together account for unit probability per round. -/
theorem acceptance_add_failure (p : ℝ) (N : ℕ) :
    acceptanceProbability p N + (1 - acceptanceProbability p N) = 1 := by ring

end QatlibQuantumEntanglement.Papers.TwoStageQkd24
