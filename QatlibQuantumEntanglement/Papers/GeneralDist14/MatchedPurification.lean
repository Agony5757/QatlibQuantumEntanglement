module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched purification and the finite round probabilities

ArXiv:1404.3594v1, Eqs. (12), (24)–(27): the accepted two-component mixture is
normalized before iteration. The round formula retains the ordered product of
normalization factors printed in Eq. (26).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GeneralDist14

/-- Squared accepted weight in the matched same-phase branch. -/
def matchedSuccess (F : ℝ) : ℝ := F ^ 2 + (1 - F) ^ 2

/-- Conditional target fidelity after one matched purification step. -/
noncomputable def matchedFidelity (F : ℝ) : ℝ := F ^ 2 / matchedSuccess F

/-- The accepted denominator is positive for nonzero target weight. -/
theorem matchedSuccess_pos {F : ℝ} (hF : 0 < F) : 0 < matchedSuccess F := by
  unfold matchedSuccess
  positivity

/-- The conditional fidelity undoes the accepted-weight normalization. -/
theorem matchedFidelity_mul_success (F : ℝ) (hF : 0 < F) :
    matchedFidelity F * matchedSuccess F = F ^ 2 := by
  exact div_mul_cancel₀ _ (ne_of_gt (matchedSuccess_pos hF))

/-- The two accepted Bell components have total conditional weight one. -/
theorem matched_weights_sum (F : ℝ) (hF : 0 < F) :
    matchedFidelity F + (1 - F) ^ 2 / matchedSuccess F = 1 := by
  unfold matchedFidelity matchedSuccess
  rw [← add_div]
  exact div_self (ne_of_gt (matchedSuccess_pos hF))

/-- Matched purification strictly increases fidelity in the interior `1/2 < F < 1`. -/
theorem matchedFidelity_strictly_improves {F : ℝ} (hF : 1 / 2 < F) (hF1 : F < 1) :
    F < matchedFidelity F := by
  have hF0 : 0 < F := by linarith
  rw [matchedFidelity, lt_div_iff₀ (matchedSuccess_pos hF0)]
  have hpos : 0 < F * (1 - F) * (2 * F - 1) :=
    mul_pos (mul_pos hF0 (sub_pos.mpr hF1)) (by linarith)
  unfold matchedSuccess
  nlinarith

/-- Probability of round `N`, with the ordered denominator product from Eq. (26).
Here `a` and `b` denote the squared magnitudes of the two component amplitudes. -/
noncomputable def roundProbability (a b F : ℝ) (N : ℕ) : ℝ :=
  (2 * (a * b) ^ N / ∏ i ∈ Finset.range N, (a ^ (2 ^ (i + 1)) + b ^ (2 ^ (i + 1)))) *
    matchedSuccess F

/-- Consecutive rounds differ by the next component and normalization factor. -/
theorem roundProbability_succ {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (F : ℝ) (N : ℕ) :
    roundProbability a b F (N + 1) = roundProbability a b F N *
      ((a * b) / (a ^ (2 ^ (N + 1)) + b ^ (2 ^ (N + 1)))) := by
  have hnext : 0 < a ^ (2 ^ (N + 1)) + b ^ (2 ^ (N + 1)) := by positivity
  have hprod : 0 < ∏ i ∈ Finset.range N, (a ^ (2 ^ (i + 1)) + b ^ (2 ^ (i + 1))) := by
    exact Finset.prod_pos fun _ _ => by positivity
  unfold roundProbability
  rw [Finset.prod_range_succ]
  field_simp [ne_of_gt hnext, ne_of_gt hprod, pow_succ]
  ring

/-- Total success weight accumulated through the first `N` rounds. -/
noncomputable def totalRoundProbability (a b F : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, roundProbability a b F (i + 1)

/-- Adding a round adds exactly its printed probability to the finite total. -/
theorem totalRoundProbability_succ (a b F : ℝ) (N : ℕ) :
    totalRoundProbability a b F (N + 1) =
      totalRoundProbability a b F N + roundProbability a b F (N + 1) := by
  exact Finset.sum_range_succ _ _

/-- Phase-flip and multipartite accepted branches share the same common-weight identity. -/
theorem accepted_branch_factor (c F : ℝ) :
    c * F ^ 2 + c * (1 - F) ^ 2 = c * matchedSuccess F := by
  unfold matchedSuccess
  ring

end QatlibQuantumEntanglement.Papers.GeneralDist14
