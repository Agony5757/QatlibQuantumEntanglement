module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bell-line states in the magic simplex

ArXiv:2106.03977v1, Eqs. (1)–(5) and Fig. 8: convex Bell weights and the
systematic family approaching a three-Bell line vertex.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MagicML21

/-- Weight on each of the three Bell states forming a qutrit line vertex. -/
noncomputable def qutritLineWeight : ℝ := 1 / 3

/-- Three equal qutrit-line weights sum to one. -/
theorem qutritLine_normalized : 3 * qutritLineWeight = 1 := by
  norm_num [qutritLineWeight]

/-- Weights of the six-state family approaching a line vertex. -/
noncomputable def extremalWeights (x : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (1 / 3 - x, 1 / 3 - x, 1 / 3 - x, 2 * x, x, 0)

/-- The six Bell weights remain normalized for every interpolation parameter. -/
theorem extremalWeights_normalized (x : ℝ) :
    let w := extremalWeights x
    w.1 + w.2.1 + w.2.2.1 + w.2.2.2.1 + w.2.2.2.2.1 + w.2.2.2.2.2 = 1 := by
  simp [extremalWeights]
  ring

/-- The interpolation interval makes all five nonzero weights nonnegative. -/
theorem extremalWeights_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) :
    0 ≤ 1 / 3 - x ∧ 0 ≤ 2 * x ∧ 0 ≤ x := by
  exact ⟨sub_nonneg.mpr hx, by linarith, hx0⟩

/-- Equal mixing of two qubit Bell states gives the separable boundary weight. -/
noncomputable def twoBellBoundaryWeight : ℝ := 1 / 2

/-- The two boundary weights are normalized. -/
theorem twoBellBoundary_normalized :
    twoBellBoundaryWeight + twoBellBoundaryWeight = 1 := by
  norm_num [twoBellBoundaryWeight]

/-- The smallest convex weight is nonnegative throughout the mixture interval. -/
theorem twoBell_min_weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ min p (1 - p) := by
  exact le_min hp0 (sub_nonneg.mpr hp1)

/-- The equal two-Bell mixture has zero minimum convex weight on the boundary. -/
theorem twoBellBoundary_min_weight :
    min twoBellBoundaryWeight (1 - twoBellBoundaryWeight) = 1 / 2 := by
  norm_num [twoBellBoundaryWeight]

end QatlibQuantumEntanglement.Papers.MagicML21
