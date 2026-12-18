module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-identical GHZ coincidence and residual normalization

ArXiv:2311.10250v1, Eqs. (5)–(8) and Appendix Eqs. (A1)–(A2).
The probability algebra is separated from the optical implementation and multi-round optimization.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NonidenticalPur23

/-- Total weight of the four identity combinations. -/
def identityWeight (f g : Fin 4 → ℝ) : ℝ := ∑ i, f i * g i

/-- Cross-combination probability expressed as total weight minus identity weight. -/
def crossWeight (f g : Fin 4 → ℝ) : ℝ :=
  (∑ i, f i) * (∑ j, g j) - identityWeight f g

/-- Identity and cross probabilities exhaust two normalized input distributions. -/
theorem identity_add_cross {f g : Fin 4 → ℝ}
    (hf : ∑ i, f i = 1) (hg : ∑ i, g i = 1) :
    identityWeight f g + crossWeight f g = 1 := by
  rw [crossWeight, hf, hg]
  ring

/-- Normalized output weight of an identity-combination branch. -/
noncomputable def outputWeight (f g : Fin 4 → ℝ) (i : Fin 4) : ℝ := f i * g i / identityWeight f g

/-- The four accepted output weights normalize whenever their total is nonzero. -/
theorem outputWeight_sum {f g : Fin 4 → ℝ} (h : identityWeight f g ≠ 0) :
    ∑ i, outputWeight f g i = 1 := by
  unfold outputWeight
  rw [← Finset.sum_div]
  change identityWeight f g / identityWeight f g = 1
  exact div_self h

/-- Common error weight of a symmetric three-photon GHZ mixture. -/
noncomputable def symmetricError (F : ℝ) : ℝ := (1 - F) / 3

/-- Accepted identity weight for two symmetric mixtures with fidelities F and G. -/
noncomputable def symmetricAcceptance (F G : ℝ) : ℝ :=
  F * G + 3 * (symmetricError F * symmetricError G)

/-- The symmetric accepted weight expands to the printed polynomial. -/
theorem symmetricAcceptance_expand (F G : ℝ) :
    symmetricAcceptance F G = (1 - F - G + 4 * F * G) / 3 := by
  unfold symmetricAcceptance symmetricError
  ring

/-- Accepted output fidelity for two non-identical symmetric mixtures. -/
noncomputable def symmetricOutput (F G : ℝ) : ℝ := F * G / symmetricAcceptance F G

/-- The accepted symmetric output improves F whenever G exceeds one quarter and both inputs are physical. -/
theorem symmetricOutput_gt_left {F G : ℝ}
    (hF0 : 0 < F) (hF1 : F < 1) (hG0 : 0 < G) (hG1 : G < 1) (hG : 1 / 4 < G) :
    F < symmetricOutput F G := by
  have hA : 0 < symmetricAcceptance F G := by
    unfold symmetricAcceptance symmetricError
    positivity
  unfold symmetricOutput
  rw [lt_div_iff₀ hA]
  have hp : 0 < (1 - F) * (4 * G - 1) :=
    mul_pos (sub_pos.mpr hF1) (by linarith)
  unfold symmetricAcceptance symmetricError
  nlinarith

/-- At the symmetric one-quarter endpoint the accepted fidelity remains one quarter. -/
theorem symmetricOutput_endpoint :
    symmetricOutput (1 / 4) (1 / 4) = 1 / 4 := by
  norm_num [symmetricOutput, symmetricAcceptance, symmetricError]

end QatlibQuantumEntanglement.Papers.NonidenticalPur23
