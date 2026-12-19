module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-two magnetic-defect states and the pure-family correction

ArXiv:2501.12446v1, Eqs. (16)–(20). The correct pure single-party concurrence
square is `4*p*a^2*(1-p*a^2)`, not the printed `4*p^2*a^2*(1-a^2)`.
The scalar identity used in the rank-two mixed-state expression is retained separately.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.MagnetGme25

/-- Squared concurrence of one single-party cut of the pure `sqrt(p)`-weighted state. -/
def correctPureCutSq (p a : ℝ) : ℝ := 4 * p * a ^ 2 * (1 - p * a ^ 2)

/-- Squared value obtained from the printed Eq. (18). -/
def printedPureCutSq (p a : ℝ) : ℝ := 4 * p ^ 2 * a ^ 2 * (1 - a ^ 2)

/-- The correct square is twice the linear entropy of the two reduced eigenvalues. -/
theorem correctPureCutSq_reduced (p a : ℝ) :
    correctPureCutSq p a = 2 * (1 - ((p * a ^ 2) ^ 2 + (1 - p * a ^ 2) ^ 2)) := by
  unfold correctPureCutSq
  ring

/-- The printed square is `p^2` times the generalized-W pure-state value. -/
theorem printedPureCutSq_weighted (p a : ℝ) :
    printedPureCutSq p a = p ^ 2 * (4 * a ^ 2 * (1 - a ^ 2)) := by
  unfold printedPureCutSq
  ring

/-- Correct pure-cut square is nonnegative on the physical interval. -/
theorem correctPureCutSq_nonneg {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : a ^ 2 ≤ 1) : 0 ≤ correctPureCutSq p a := by
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  have hp : 0 ≤ p * a ^ 2 := mul_nonneg hp0 ha0
  have hpa : p * a ^ 2 ≤ 1 := by nlinarith
  unfold correctPureCutSq
  positivity

/-- The printed value is also nonnegative, despite not being the pure concurrence. -/
theorem printedPureCutSq_nonneg {p a : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (ha : a ^ 2 ≤ 1) : 0 ≤ printedPureCutSq p a := by
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  unfold printedPureCutSq
  positivity

/-- Both formulas vanish at zero weight. -/
theorem pure_cut_at_zero (a : ℝ) :
    correctPureCutSq 0 a = 0 ∧ printedPureCutSq 0 a = 0 := by
  norm_num [correctPureCutSq, printedPureCutSq]

/-- The two formulas agree only at the pure generalized-W endpoint in general. -/
theorem pure_cut_at_one (a : ℝ) :
    correctPureCutSq 1 a = 4 * a ^ 2 * (1 - a ^ 2) ∧
      printedPureCutSq 1 a = 4 * a ^ 2 * (1 - a ^ 2) := by
  constructor
  · unfold correctPureCutSq
    ring
  · unfold printedPureCutSq
    ring

/-- A normalized generalized-W example for which the printed pure formula fails. -/
theorem printed_pure_formula_counterexample :
    printedPureCutSq (1 / 2) (1 / 2) = 3 / 16 ∧
      correctPureCutSq (1 / 2) (1 / 2) = 7 / 16 := by
  norm_num [printedPureCutSq, correctPureCutSq]

/-- The counterexample uses normalized amplitudes `(1/2,1/2,1/sqrt2)` up to phase. -/
theorem counterexample_amplitudes_normalized :
    (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 + (1 / 2) = 1 := by
  norm_num

/-- The printed pure formula underestimates this example by `1/4` in the square. -/
theorem printed_pure_formula_defect :
    correctPureCutSq (1 / 2) (1 / 2) - printedPureCutSq (1 / 2) (1 / 2) = 1 / 4 := by
  norm_num [printedPureCutSq, correctPureCutSq]

/-- Equation (20)'s second scalar identity in terms of the printed RDM entries. -/
theorem rankTwo_second_component (p a : ℝ) :
    4 * (p * a ^ 2) * (1 - (1 - p) - p * a ^ 2) = printedPureCutSq p a := by
  unfold printedPureCutSq
  ring

/-- The same scalar identity specializes to the counterexample. -/
theorem rankTwo_second_component_example :
    4 * ((1 / 2 : ℝ) * (1 / 2) ^ 2) *
      (1 - (1 - 1 / 2) - (1 / 2) * (1 / 2) ^ 2) = 3 / 16 := by
  norm_num

/-- Bounds separating one, two and three localized levels. -/
theorem localized_thresholds {d : ℕ} (hd : 0 < d) :
    0 < (1 : ℝ) / d ∧ (1 : ℝ) / d < 3 / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · positivity
  · exact (div_lt_div_iff_of_pos_right hdR).2 (by norm_num)

/-- Reflection symmetry and normalization give the two independent W amplitudes. -/
theorem reflection_amplitudes {a1 a2 : ℝ} (h : 2 * a1 ^ 2 + a2 ^ 2 = 1) :
    a2 ^ 2 = 1 - 2 * a1 ^ 2 := by
  linarith

end QatlibQuantumEntanglement.Papers.MagnetGme25
