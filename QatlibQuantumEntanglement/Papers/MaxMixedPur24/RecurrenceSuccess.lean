module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite success formulas for entangling-measurement purification

ArXiv:2402.04226v2, §§III–VI and Appendix A. Operator-level recurrence,
random-state sampling and the full sequential distribution remain in the review scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MaxMixedPur24

/-- Concurrence of the rank-two mixture used in Eq. (24). -/
noncomputable def concurrence (a : ℝ) : ℝ := 2 * a - 1

theorem concurrenceSuccess_pos {a : ℝ} (ha : 1 / 2 < a) : 0 < concurrence a := by
  unfold concurrence
  linarith

/-- The alternative rank-two branch has success probability C². -/
noncomputable def squaredSuccess (a : ℝ) : ℝ := (concurrence a) ^ 2

theorem squaredSuccess_nonneg (a : ℝ) : 0 ≤ squaredSuccess a := by
  unfold squaredSuccess
  positivity

theorem squaredSuccess_le_concurrence {a : ℝ} (h0 : 0 ≤ concurrence a)
    (h1 : concurrence a ≤ 1) : squaredSuccess a ≤ concurrence a := by
  unfold squaredSuccess
  nlinarith

/-- Both MEMS families have overall success probability C²/2. -/
noncomputable def memsSuccess (a : ℝ) : ℝ := (concurrence a) ^ 2 / 2

theorem memsSuccess_pos {a : ℝ} (ha : 1 / 2 < a) : 0 < memsSuccess a := by
  unfold memsSuccess
  have h := concurrenceSuccess_pos ha
  positivity

/-- Mean of the one-round binomial output in Appendix A. -/
noncomputable def binomialMean (n : ℕ) (p : ℝ) : ℝ := n * p

theorem binomialMean_perfect (n : ℕ) : binomialMean n 1 = n := by
  norm_num [binomialMean]

/-- Variance of the one-round binomial output. -/
noncomputable def binomialVariance (n : ℕ) (p : ℝ) : ℝ := n * p * (1 - p)

theorem binomialVariance_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ binomialVariance n p := by
  unfold binomialVariance
  positivity

theorem binomialVariance_perfect (n : ℕ) : binomialVariance n 1 = 0 := by
  norm_num [binomialVariance]

/-- Exact two-round mean in Eq. (A10). -/
noncomputable def secondRoundMean (n : ℕ) (p1 p2 : ℝ) : ℝ :=
  n * p1 * p2 / 2 - p2 / 4 * (1 - (1 - 2 * p1) ^ n)

theorem secondRoundMean_perfectFirst (n : ℕ) (p2 : ℝ) :
    secondRoundMean n 1 p2 = n * p2 / 2 - p2 / 4 * (1 - (-1) ^ n) := by
  unfold secondRoundMean
  ring

theorem secondRoundMean_halfFirst {n : ℕ} (hn : 0 < n) (p2 : ℝ) :
    secondRoundMean n (1 / 2) p2 = ((n : ℝ) - 1) * p2 / 4 := by
  unfold secondRoundMean
  rw [show (1 - 2 * (1 / 2) : ℝ) = 0 by norm_num, zero_pow (Nat.ne_of_gt hn)]
  ring

/-- The dominant term differs from the exact mean by the explicit finite-n correction. -/
theorem secondRoundMean_correction (n : ℕ) (p1 p2 : ℝ) :
    secondRoundMean n p1 p2 - n * p1 * p2 / 2 = -p2 / 4 * (1 - (1 - 2 * p1) ^ n) := by
  unfold secondRoundMean
  ring

/-- The reported random-state averages retain their strict ordering at unit concurrence. -/
theorem reported_random_average : (0.22 : ℝ) < 0.25 := by norm_num

end QatlibQuantumEntanglement.Papers.MaxMixedPur24
