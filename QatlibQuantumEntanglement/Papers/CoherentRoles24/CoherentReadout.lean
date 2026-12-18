module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Coherent role-exchange readout weights

ArXiv:2408.00844v2, §3.1 Eq. (16): accepted squared Bell weights are normalized by the
postselection probability before evaluating output fidelity.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CoherentRoles24

variable {ι : Type*} [Fintype ι]

/-- Squared weight in the target Bell component of the retained output. -/
def targetWeight (p : ι → Fin 2 → ℝ) : ℝ := ∑ i, p i 0 ^ 2

/-- Squared weight in the residual phase-error component. -/
def phaseWeight (p : ι → Fin 2 → ℝ) : ℝ := ∑ i, p i 1 ^ 2

/-- Probability of the accepted measurement branches. -/
def acceptedProbability (p : ι → Fin 2 → ℝ) : ℝ := targetWeight p + phaseWeight p

/-- Conditional output fidelity after accepted coherent readout. -/
noncomputable def outputFidelity (p : ι → Fin 2 → ℝ) : ℝ := targetWeight p / acceptedProbability p

/-- Squared Bell weights are nonnegative. -/
theorem targetWeight_nonneg (p : ι → Fin 2 → ℝ) : 0 ≤ targetWeight p := by
  unfold targetWeight
  positivity

/-- Residual phase-error weights are nonnegative. -/
theorem phaseWeight_nonneg (p : ι → Fin 2 → ℝ) : 0 ≤ phaseWeight p := by
  unfold phaseWeight
  positivity

/-- Target and residual-error weights account for all accepted probability. -/
theorem output_add_phase {p : ι → Fin 2 → ℝ} (h : acceptedProbability p ≠ 0) :
    outputFidelity p + phaseWeight p / acceptedProbability p = 1 := by
  have h' : targetWeight p + phaseWeight p ≠ 0 := by
    simpa [acceptedProbability] using h
  unfold outputFidelity acceptedProbability
  rw [← add_div, div_self h']

/-- Conditional output fidelity is a probability whenever acceptance has positive probability. -/
theorem outputFidelity_mem {p : ι → Fin 2 → ℝ} (h : 0 < acceptedProbability p) :
    0 ≤ outputFidelity p ∧ outputFidelity p ≤ 1 := by
  constructor
  · exact div_nonneg (targetWeight_nonneg p) h.le
  · unfold outputFidelity
    rw [div_le_one h]
    exact le_add_of_nonneg_right (phaseWeight_nonneg p)

/-- If every accepted weight vanishes, the acceptance probability vanishes. -/
theorem acceptedProbability_eq_zero {p : ι → Fin 2 → ℝ}
    (h0 : ∀ i, p i 0 = 0) (h1 : ∀ i, p i 1 = 0) : acceptedProbability p = 0 := by
  simp [acceptedProbability, targetWeight, phaseWeight, h0, h1]

end QatlibQuantumEntanglement.Papers.CoherentRoles24
