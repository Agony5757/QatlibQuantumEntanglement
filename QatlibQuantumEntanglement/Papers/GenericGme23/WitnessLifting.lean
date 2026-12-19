module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Decide
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite-to-GME lifting and finite witness certificates

ArXiv:2211.05563v1. The abstract order steps and explicit finite weights are separated from
spectral-decomposition and asymptotic obligations. The distance example checks the two printed
`V_k` conventions without repairing the graph construction by assertion.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.GenericGme23

/-- The lifting order inequality transfers nonnegativity through the upper bound. -/
theorem lift_nonneg {lifted bipartite : ℝ} (h : 0 ≤ bipartite) (hl : bipartite ≤ lifted) :
    0 ≤ lifted := h.trans hl

/-- The optimal bipartite witness is negative on a nonproduct two-level Schmidt state. -/
theorem schmidt_witness_negative {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) : a ^ 2 + b ^ 2 - 1 < 0 := by
  nlinarith [mul_pos ha hb]

/-- Squared middle-sector coefficient of the W construction, using natural-number floor. -/
noncomputable def wSecondCoeffSq (n : ℕ) : ℝ :=
  ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) / (n : ℝ) ^ 2

/-- Explicit W-sector coefficients for three and four qubits. -/
theorem wSecondCoeffSq_three_four : wSecondCoeffSq 3 = 2 / 9 ∧ wSecondCoeffSq 4 = 1 / 4 := by
  constructor <;> norm_num [wSecondCoeffSq]

/-- Explicit W-sector coefficients for five and six qubits. -/
theorem wSecondCoeffSq_five_six : wSecondCoeffSq 5 = 6 / 25 ∧ wSecondCoeffSq 6 = 1 / 4 := by
  constructor <;> norm_num [wSecondCoeffSq]

/-- Fidelity-witness tolerance used by the W comparison. -/
noncomputable def wFidelityTolerance (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ n))

/-- The first two fidelity-tolerance values are exact. -/
theorem wFidelityTolerance_two_three :
    wFidelityTolerance 2 = 2 / 3 ∧ wFidelityTolerance 3 = 8 / 21 := by
  norm_num [wFidelityTolerance]

/-- Decidable all-pairs minimum-distance convention on indexed positions. -/
def spaced (gap : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun a => xs.all (fun b => if a < b then decide (a + gap < b) else true))

/-- `1001001` has three pairwise distances equal to three. -/
def distanceExample : List ℕ := [0, 3, 6]

/-- The main-text distance-two convention accepts the rank-three example. -/
theorem distanceExample_main : spaced 2 distanceExample = true := by
  native_decide

/-- The appendix's distance-`k` convention rejects the same example at `k=3`. -/
theorem distanceExample_appendix : spaced 3 distanceExample = false := by
  native_decide

/-- The example meets the printed `ceil(n/3)` rank bound for seven qubits. -/
theorem distanceExample_rank_bound : distanceExample.length ≤ (7 + 2) / 3 := by
  native_decide

/-- The explicit four-qubit `V1` list has eleven members. -/
def clusterV1 : List (List Bool) :=
  [[false,false,false,true], [false,false,true,false], [false,false,true,true],
   [false,true,false,false], [false,true,false,true], [false,true,true,false],
   [false,true,true,true], [true,false,false,false], [true,false,true,false],
   [true,true,false,false], [true,true,true,false]]

/-- The explicit four-qubit `V2` list has four members. -/
def clusterV2 : List (List Bool) :=
  [[true,false,false,true], [true,false,true,true],
   [true,true,false,true], [true,true,true,true]]

/-- The printed four-qubit list sizes are exact. -/
theorem cluster_list_lengths : clusterV1.length = 11 ∧ clusterV2.length = 4 := by
  native_decide

/-- The four-qubit coefficients sum to the value used by the explicit witness. -/
theorem cluster_coefficient_sum : (11 : ℝ) + 4 / 3 - 1 = 34 / 3 := by
  norm_num

/-- One-parameter four-qubit singlet coefficient. -/
noncomputable def singletAlpha (a : ℝ) : ℝ :=
  max ((1 + 3 * (1 - a ^ 2)) / 4) ((1 + 3 * a ^ 2) / 4)

/-- The singlet coefficient is at least `5/8` throughout the normalized interval. -/
theorem singletAlpha_lower {a : ℝ} : 5 / 8 ≤ singletAlpha a := by
  unfold singletAlpha
  by_cases h : 1 / 2 ≤ a ^ 2
  · rw [max_eq_right (by linarith : (1 + 3 * (1 - a ^ 2)) / 4 ≤ (1 + 3 * a ^ 2) / 4)]
    linarith
  · have h' : a ^ 2 ≤ 1 / 2 := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left (by linarith : (1 + 3 * a ^ 2) / 4 ≤ (1 + 3 * (1 - a ^ 2)) / 4)]
    linarith

/-- Both branches dominate the third coefficient `1/4` from the general construction. -/
theorem singletAlpha_branches {a : ℝ} (ha0 : 0 ≤ a ^ 2) (ha1 : a ^ 2 ≤ 1) :
    1 / 4 ≤ (1 + 3 * (1 - a ^ 2)) / 4 ∧ 1 / 4 ≤ (1 + 3 * a ^ 2) / 4 := by
  constructor <;> linarith [ha0, ha1]

/-- Universal fidelity upper bound specialized to three qubits. -/
theorem unfaithful_upper_three_qubits : (1 - 1 / 2 : ℝ) / (1 - 1 / 2 ^ 3) = 4 / 7 := by
  norm_num

/-- A finer witness and a nondecreasing estimate improve the lower bound at the same state. -/
theorem finer_witness_improves_bound {w1 w2 : ℝ} (h : w2 ≤ w1)
    (estimate1 estimate2 : ℝ → ℝ)
    (h12 : ∀ x, estimate1 x ≤ estimate2 x)
    (hmono : ∀ {x y : ℝ}, x ≤ y → estimate2 y ≤ estimate2 x) :
    estimate1 w1 ≤ estimate2 w2 := by
  exact (h12 w1).trans (hmono h)

/-- The six-qubit singlet coefficients have the printed ordering. -/
theorem singlet6_coefficient_order :
    (0 : ℝ) ≤ 1 / 8 ∧ 1 / 8 ≤ 1 / 4 ∧ 1 / 4 ≤ 1 / 2 := by
  norm_num

end QatlibQuantumEntanglement.Papers.GenericGme23
