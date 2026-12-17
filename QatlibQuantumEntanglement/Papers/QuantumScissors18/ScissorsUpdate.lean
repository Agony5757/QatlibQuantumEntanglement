module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum-scissors output norm and heralded success renormalization

ArXiv:1812.00355v2, Eq. (2) and Eq. (6): the printed scissors operator is followed here by the
input-dependent conditional normalization, and the deterministic-injection success probability is
conditioned on `N` independent single-photon heralding events.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QuantumScissors18

/-- Squared norm after applying the printed prefactor `1 / √(1+g²)` to real truncated amplitudes. -/
noncomputable def printedNormSq (a0 a1 g : ℝ) : ℝ :=
  (a0 ^ 2 + g ^ 2 * a1 ^ 2) / (1 + g ^ 2)

/-- For a normalized truncated input, the printed operator changes the norm by exactly
`((g²-1)|a1|²-g²)/(1+g²)`. -/
theorem printedNormSq_sub_one {a0 a1 g : ℝ} (h : a0 ^ 2 + a1 ^ 2 = 1) :
    printedNormSq a0 a1 g - 1 = ((g ^ 2 - 1) * a1 ^ 2 - g ^ 2) / (1 + g ^ 2) := by
  have hden : 1 + g ^ 2 ≠ 0 := by positivity
  unfold printedNormSq
  field_simp
  linear_combination h

/-- The printed prefactor is not a state normalization for every input: the normalized vacuum
input with gain two retains only one fifth of the squared norm. -/
theorem printedNormSq_vacuum_gain_two :
    printedNormSq 1 0 2 = 1 / 5 ∧ printedNormSq 1 0 2 ≠ 1 := by
  norm_num [printedNormSq]

/-- Correct scale for the normalized conditional output on the truncated subspace. -/
noncomputable def scissorsScale (a0 a1 g : ℝ) : ℝ :=
  1 / Real.sqrt (a0 ^ 2 + g ^ 2 * a1 ^ 2)

/-- Squared norm after applying the input-dependent conditional scale. -/
noncomputable def conditionalNormSq (a0 a1 g : ℝ) : ℝ :=
  (a0 ^ 2 + g ^ 2 * a1 ^ 2) * (scissorsScale a0 a1 g) ^ 2

/-- The conditional output is normalized whenever the truncated amplified vector is nonzero. -/
theorem conditionalNormSq_eq_one {a0 a1 g : ℝ} (h : 0 < a0 ^ 2 + g ^ 2 * a1 ^ 2) :
    conditionalNormSq a0 a1 g = 1 := by
  rw [conditionalNormSq, scissorsScale, div_pow, one_pow, Real.sq_sqrt h.le]
  exact mul_div_cancel₀ _ (ne_of_gt h)

/-- Probability of the weak-TMSV idler heralding one photon. -/
noncomputable def heraldProbability (μ : ℝ) : ℝ := μ / (μ + 1)

/-- Eq. (6), generalized to `N` scissors: joint success divided by all `N` heralding probabilities. -/
noncomputable def conditionalSuccess (N : ℕ) (joint μ : ℝ) : ℝ :=
  joint / (heraldProbability μ) ^ N

/-- The heralded probability is positive for every positive auxiliary mean photon number. -/
theorem heraldProbability_pos {μ : ℝ} (hμ : 0 < μ) : 0 < heraldProbability μ := by
  unfold heraldProbability
  positivity

/-- Conditional and joint success probabilities satisfy the exact conditioning identity. -/
theorem conditionalSuccess_mul_heralds (N : ℕ) (joint μ : ℝ) (hμ : 0 < μ) :
    conditionalSuccess N joint μ * (heraldProbability μ) ^ N = joint := by
  unfold conditionalSuccess
  exact div_mul_cancel₀ joint (pow_ne_zero N (ne_of_gt (heraldProbability_pos hμ)))

end QatlibQuantumEntanglement.Papers.QuantumScissors18
