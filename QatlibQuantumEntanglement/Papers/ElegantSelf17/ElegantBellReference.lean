module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The exact elegant Bell coefficient table and qubit reference score

ArXiv:1706.02130v2, Eq. (1) and the finite Pauli realization.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ElegantSelf17

/-- The three-by-four coefficient table in the original outcome convention. -/
def coefficients : Fin 3 → Fin 4 → ℝ :=
  ![![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]]

/-- Alice's Cartesian axes. -/
def alice (i j : Fin 3) : ℝ := if j = i then 1 else 0

/-- Bob's tetrahedral axes with the second coordinate reflected for
the even Bell correlation convention. -/
noncomputable def bob (j : Fin 4) : Fin 3 → ℝ :=
  ![coefficients 0 j / Real.sqrt 3,
    -coefficients 1 j / Real.sqrt 3,
    coefficients 2 j / Real.sqrt 3]

/-- Each entry of the ideal even-Bell correlation table is the
corresponding coefficient divided by the tetrahedral length. -/
theorem ideal_entry (i : Fin 3) (j : Fin 4) :
    QatlibQuantumEntanglement.Papers.FullBloch25.correlation (alice i) (bob j) =
      coefficients i j / Real.sqrt 3 := by
  rw [QatlibQuantumEntanglement.Papers.FullBloch25.correlation_eq]
  fin_cases i <;> norm_num [alice, bob, neg_div]

/-- The actual qubit reference reaches the precise elegant Bell value. -/
theorem ideal_score :
    (∑ i, ∑ j, coefficients i j *
      QatlibQuantumEntanglement.Papers.FullBloch25.correlation (alice i) (bob j)) =
      4 * Real.sqrt 3 := by
  simp_rw [ideal_entry]
  norm_num [Fin.sum_univ_succ, coefficients]
  have h₀ : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  field_simp
  nlinarith

end QatlibQuantumEntanglement.Papers.ElegantSelf17
