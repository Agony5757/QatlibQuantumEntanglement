module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested-purification fidelity and resource recurrences

ArXiv:quant-ph/9808065v1, Eqs. (8)–(21). General Fmin/Fmax analysis and
simulation timings remain separate from the exact finite recurrences.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.Repeater98

/-- The numerator of the noisy Bennett map in Eq. (9). -/
noncomputable def bennettNumerator (F p2 eta : ℝ) : ℝ :=
  (F ^ 2 + ((1 - F) / 3) ^ 2) * (eta ^ 2 + (1 - eta) ^ 2) +
    (F * ((1 - F) / 3) + ((1 - F) / 3) ^ 2) * (2 * eta * (1 - eta)) +
      (1 - p2 ^ 2) / (8 * p2 ^ 2)

/-- The success denominator of the noisy Bennett map in Eq. (9). -/
noncomputable def bennettDenominator (F p2 eta : ℝ) : ℝ :=
  (F ^ 2 + (2 / 3) * F * (1 - F) + (5 / 9) * (1 - F) ^ 2) *
      (eta ^ 2 + (1 - eta) ^ 2) +
    (F * ((1 - F) / 3) + ((1 - F) / 3) ^ 2) * (8 * eta * (1 - eta)) +
      4 * ((1 - p2 ^ 2) / (8 * p2 ^ 2))

noncomputable def bennettStep (F p2 eta : ℝ) : ℝ :=
  bennettNumerator F p2 eta / bennettDenominator F p2 eta

/-- F=1/4 is a fixed point independently of the operation parameters. -/
theorem bennettStep_quarter {p2 eta : ℝ}
    (hd : bennettDenominator (1 / 4) p2 eta ≠ 0) :
    bennettStep (1 / 4) p2 eta = 1 / 4 := by
  unfold bennettStep
  rw [div_eq_iff hd]
  unfold bennettNumerator bennettDenominator
  ring

/-- The perfect-operation lower nontrivial fixed point. -/
theorem bennettStep_perfect_half : bennettStep (1 / 2) 1 1 = 1 / 2 := by
  norm_num [bennettStep, bennettNumerator, bennettDenominator]

/-- The perfect-operation attracting endpoint. -/
theorem bennettStep_perfect_one : bennettStep 1 1 1 = 1 := by
  norm_num [bennettStep, bennettNumerator, bennettDenominator]

/-- The radicand in the perfect-measurement fixed points in Eq. (12). -/
noncomputable def fixpointDiscriminant (p2 : ℝ) : ℝ := 10 - 9 / p2 ^ 2

theorem fixpointDiscriminant_perfect : fixpointDiscriminant 1 = 1 := by
  norm_num [fixpointDiscriminant]

theorem fixpointDiscriminant_threshold {p2 : ℝ}
    (h : p2 ^ 2 = 9 / 10) : fixpointDiscriminant p2 = 0 := by
  unfold fixpointDiscriminant
  rw [h]
  norm_num

/-- Eq. (19), including the N−1 operation-noise factors and N input-Werner factors. -/
noncomputable def connectionFidelity (N : ℕ) (F p1 p2 eta : ℝ) : ℝ :=
  (1 + 3 * (p1 * p2) ^ (N - 1) * ((4 * eta - 1) / 3) ^ (N - 1) * ((4 * F - 1) / 3) ^ N) / 4

theorem connectionFidelity_perfect (N : ℕ) :
    connectionFidelity N 1 1 1 1 = 1 := by
  norm_num [connectionFidelity]

/-- Total elementary pairs after n nesting levels. -/
noncomputable def nestedPairs (L M : ℝ) (n : ℕ) : ℝ := (L * M) ^ n

theorem nestedPairs_factor (L M : ℝ) (n : ℕ) : nestedPairs L M n = L ^ n * M ^ n := by
  unfold nestedPairs
  rw [mul_pow]

theorem nestedPairs_one (L M : ℝ) : nestedPairs L M 1 = L * M := by
  simp [nestedPairs]

/-- Scheme C needs one additional stored pair at each nesting level. -/
noncomputable def schemeCStorage (n : ℕ) : ℝ := 1 + n

theorem schemeCStorage_zero : schemeCStorage 0 = 1 := by
  norm_num [schemeCStorage]

/-- Eq. (14), the auxiliary-pair resource recurrence. -/
noncomputable def nextResource (m p : ℝ) : ℝ := (m + 1) / p

/-- Eq. (16), the total-step recurrence. -/
noncomputable def nextSteps (s p : ℝ) : ℝ := (s + 1) / p

theorem nextResource_one (m : ℝ) : nextResource m 1 = m + 1 := by
  unfold nextResource
  ring

theorem nextSteps_one (s : ℝ) : nextSteps s 1 = s + 1 := by
  unfold nextSteps
  ring

/-- Unit-success resource iteration with M0=1. -/
noncomputable def perfectResources : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextResource (perfectResources n) 1

theorem perfectResources_eq (n : ℕ) : perfectResources n = n + 1 := by
  induction n with
  | zero => norm_num [perfectResources]
  | succ n ih => simp [perfectResources, ih, nextResource_one]

/-- Unit-success step iteration with S0=0. -/
noncomputable def perfectSteps : ℕ → ℝ
  | 0 => 0
  | n + 1 => nextSteps (perfectSteps n) 1

theorem perfectSteps_eq (n : ℕ) : perfectSteps n = n := by
  induction n with
  | zero => norm_num [perfectSteps]
  | succ n ih => simp [perfectSteps, ih, nextSteps_one]

/-- Parallel connection uses logarithmic rather than linear depth for a power of two. -/
def parallelDepth (segments : ℕ) : ℕ := Nat.log 2 segments

theorem parallelDepth_eight : parallelDepth 8 = 3 := by
  decide

end QatlibQuantumEntanglement.Papers.Repeater98
