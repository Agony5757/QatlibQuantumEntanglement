module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional errors for postselected diagonal tests

ArXiv:2601.00383v2, Appendix VI C: the two deciding outcomes of a three-outcome test are
normalized by their total probability, with the third outcome discarded by postselection.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ProbDistill26

/-- Probability of either deciding outcome in a postselected diagonal test. -/
def decidingProbability (a b : ℝ) : ℝ := a + b

/-- Conditional probability of the first deciding outcome. -/
noncomputable def conditionalFirst (a b : ℝ) : ℝ := a / decidingProbability a b

/-- Conditional probability of the second deciding outcome. -/
noncomputable def conditionalSecond (a b : ℝ) : ℝ := b / decidingProbability a b

/-- The two conditional deciding outcomes form a probability distribution. -/
theorem conditional_errors_add_one {a b : ℝ} (h : decidingProbability a b ≠ 0) :
    conditionalFirst a b + conditionalSecond a b = 1 := by
  unfold conditionalFirst conditionalSecond decidingProbability at *
  field_simp

/-- The unnormalized deciding weights and the abstention weight account for unit probability. -/
theorem deciding_add_abstention (a b c : ℝ) :
    decidingProbability a b + c = 1 ↔ a + b + c = 1 := by
  unfold decidingProbability
  constructor <;> intro h <;> linarith

/-- Multiplicative factor in the reversed postselected-testing formula. -/
noncomputable def reversedTestingFactor (ε Ω : ℝ) : ℝ := 1 + ε / (1 - ε) * Ω

/-- The reversed-testing factor is positive throughout the stated error range. -/
theorem reversedTestingFactor_pos {ε Ω : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hΩ : 0 < Ω) :
    0 < reversedTestingFactor ε Ω := by
  have hratio : 0 ≤ ε / (1 - ε) := div_nonneg hε0 (sub_pos.mpr hε1).le
  unfold reversedTestingFactor
  positivity

/-- Zero conditional error gives the trivial multiplicative factor one. -/
theorem reversedTestingFactor_at_zero (Ω : ℝ) : reversedTestingFactor 0 Ω = 1 := by
  simp [reversedTestingFactor]

end QatlibQuantumEntanglement.Papers.ProbDistill26
