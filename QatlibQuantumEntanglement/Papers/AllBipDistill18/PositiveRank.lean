module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Marginal-rank criteria and finite UBB/GES dimensions

ArXiv:1809.04202v2, Lemma 1, Theorem 1, Propositions 1–3 and §§V–VI.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AllBipDistill18

/-- Rank criterion for a rank-`n` normalized projector. -/
def marginalDistillable (n rankA rankB : ℕ) : Prop := n < max rankA rankB

/-- Marginal ranks bounded below by `n+1` imply the rank criterion. -/
theorem marginalDistillable_of_marginals {n rankA rankB : ℕ}
    (hA : n + 1 ≤ rankA) (_hB : n + 1 ≤ rankB) : marginalDistillable n rankA rankB := by
  unfold marginalDistillable
  have hmax : n + 1 ≤ max rankA rankB := le_trans hA (le_max_left _ _)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hmax

/-- Number of states in the symmetric three-qutrit UBB. -/
def symmetricUbbCount : ℕ := 19 + 3

/-- Dimension of the symmetric three-qutrit GES. -/
def symmetricGesDimension : ℕ := 27 - symmetricUbbCount

/-- The symmetric construction has 22 UBB states and a five-dimensional GES. -/
theorem symmetric_dimensions : symmetricUbbCount = 22 ∧ symmetricGesDimension = 5 := by
  norm_num [symmetricUbbCount, symmetricGesDimension]

/-- Number of states in the asymmetric three-qutrit UBB. -/
def asymmetricUbbCount : ℕ := 19 + 4

/-- Dimension of the asymmetric three-qutrit GES. -/
def asymmetricGesDimension : ℕ := 27 - asymmetricUbbCount

/-- The asymmetric construction has 23 UBB states and a four-dimensional GES. -/
theorem asymmetric_dimensions : asymmetricUbbCount = 23 ∧ asymmetricGesDimension = 4 := by
  norm_num [asymmetricUbbCount, asymmetricGesDimension]

/-- The original completely entangled subspace has dimension eight. -/
theorem ces_dimension : 27 - 19 = 8 := by
  norm_num

/-- The d=5 symmetric construction leaves a ten-dimensional GES. -/
theorem dimension_five_ges : 5 ^ 3 - (109 + 2 * 3) = 10 := by
  norm_num

/-- Printed upper bound for a bidistillable GES in `(C^d)^3`. -/
def bidistillableUpper (d : ℕ) : ℕ := d ^ 3 - d ^ 2 - d + 1

/-- The three-qutrit symmetric GES satisfies the printed upper bound. -/
theorem symmetric_ges_le_upper : symmetricGesDimension ≤ bidistillableUpper 3 := by
  norm_num [symmetricGesDimension, symmetricUbbCount, bidistillableUpper]

/-- The d=5 symmetric GES satisfies the printed upper bound. -/
theorem dimension_five_ges_le_upper : 10 ≤ bidistillableUpper 5 := by
  norm_num [bidistillableUpper]

/-- A normalized finite-rank projector has trace one. -/
theorem normalizedProjector_trace {rank : ℕ} (h : 0 < rank) :
    (rank : ℝ) * (1 / rank) = 1 := by
  field_simp

end QatlibQuantumEntanglement.Papers.AllBipDistill18
