module

public import QatlibQuantumEntanglement.Papers.ExpActBound11.SmolinActivationTable
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noisy Smolin-state product-cut weights and witness threshold

ArXiv:1005.1258v2, Eqs. (1)–(2) and Appendix A: the four Bell-pair components are product
states across each two-two cut, while the ideal witness value `-2` crosses zero at `p = 2/3`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpBound10

open QatlibQuantumEntanglement.Papers.ExpActBound11

/-- Each of the four equally weighted Bell-pair components in the `AB:CD` product decomposition. -/
noncomputable def abCdWeight (p : ℝ) (_i : BellIdx) : ℝ := (1 - p) / 4

/-- The same four Bell-pair component weights after regrouping to `AC:BD`. -/
noncomputable def acBdWeight (p : ℝ) (_i : BellIdx) : ℝ := (1 - p) / 4

/-- The same four Bell-pair component weights after regrouping to `AD:BC`. -/
noncomputable def adBcWeight (p : ℝ) (_i : BellIdx) : ℝ := (1 - p) / 4

/-- All three two-two cuts share the printed four-component product mixture. -/
theorem product_cut_weights (p : ℝ) (i : BellIdx) :
    abCdWeight p i = acBdWeight p i ∧ abCdWeight p i = adBcWeight p i := ⟨rfl, rfl⟩

/-- Bell-component mass plus the white-noise mass is normalized. -/
theorem noisySmolin_trace (p : ℝ) :
    (∑ i : BellIdx, abCdWeight p i) + p = 1 := by
  simp [abCdWeight]
  ring

/-- Every product-mixture weight is nonnegative for `p ≤ 1`. -/
theorem abCdWeight_nonneg {p : ℝ} (hp : p ≤ 1) (i : BellIdx) : 0 ≤ abCdWeight p i := by
  dsimp [abCdWeight]
  linarith

/-- At the printed separability boundary each of the four Bell components has weight `1/12`. -/
theorem abCdWeight_at_boundary (i : BellIdx) : abCdWeight (2 / 3 : ℝ) i = 1 / 12 := by
  norm_num [abCdWeight]

/-- Ideal Smolin witness value obtained by averaging the four Bell components. -/
noncomputable def idealWitness : ℝ :=
  ∑ i : BellIdx, (1 / 4 : ℝ) *
    (1 - ((pauliEigenSign 0 i) ^ 2 + (pauliEigenSign 1 i) ^ 2 + (pauliEigenSign 2 i) ^ 2))

/-- The ideal Smolin state has witness expectation `-2`. -/
theorem idealWitness_eq : idealWitness = -2 := by
  simp [idealWitness, smolin_component_witness]

/-- White noise has witness expectation one because the three Pauli products are traceless. -/
noncomputable def noisyWitness (p : ℝ) : ℝ := (1 - p) * idealWitness + p

/-- Exact witness value of `ρS(p)`. -/
theorem noisyWitness_eq (p : ℝ) : noisyWitness p = -2 + 3 * p := by
  rw [noisyWitness, idealWitness_eq]
  ring

/-- The witness detects exactly the printed entangled regime `p < 2/3`. -/
theorem noisyWitness_neg_iff (p : ℝ) : noisyWitness p < 0 ↔ p < 2 / 3 := by
  rw [noisyWitness_eq]
  constructor <;> intro h <;> linarith

/-- The expectation vanishes at the boundary. -/
theorem noisyWitness_boundary : noisyWitness (2 / 3 : ℝ) = 0 := by
  norm_num [noisyWitness_eq]

end QatlibQuantumEntanglement.Papers.ExpBound10
