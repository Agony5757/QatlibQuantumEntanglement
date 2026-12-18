module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalized two-qubit Choi state and its channel marginal

ArXiv:1803.10111v2, §III B Eqs. (14)–(15): the normalized Choi state of the identity channel
has unit trace, maximally mixed input marginal and positive-semidefinite rank-one form.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PracticalDist18

/-- Real matrix representative of the normalized two-qubit Choi state. -/
abbrev ChoiMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ

/-- Unnormalized maximally entangled vector in the computational basis. -/
def choiVector : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0

/-- Normalized rank-one Choi matrix of the two-qubit identity channel. -/
noncomputable def normalizedChoi : ChoiMatrix := (1 / 2 : ℝ) • Matrix.vecMulVec choiVector choiVector

/-- Marginal on the input reference system. -/
def inputMarginal (C : ChoiMatrix) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => ∑ i, C (a, i) (b, i)

/-- Marginal on the channel output system. -/
def outputMarginal (C : ChoiMatrix) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => ∑ i, C (i, a) (i, b)

/-- The normalized Choi matrix is positive semidefinite. -/
theorem normalizedChoi_posSemidef : normalizedChoi.PosSemidef := by
  have h : (Matrix.vecMulVec choiVector choiVector).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_star_self (a := choiVector)
  exact h.smul (by norm_num)

/-- The normalized Choi matrix has trace one. -/
theorem normalizedChoi_trace : normalizedChoi.trace = 1 := by
  norm_num [normalizedChoi, Matrix.trace, Matrix.vecMulVec_apply, choiVector,
    Fin.sum_univ_two, Fintype.sum_prod_type, Prod.mk.injEq]

/-- The input marginal is half the identity, the Choi channel condition in Eq. (15). -/
theorem normalizedChoi_inputMarginal : inputMarginal normalizedChoi = (1 / 2 : ℝ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [inputMarginal, normalizedChoi, Matrix.vecMulVec_apply, choiVector,
      Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]

/-- The output marginal is also half the identity for the identity channel. -/
theorem normalizedChoi_outputMarginal : outputMarginal normalizedChoi = (1 / 2 : ℝ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [outputMarginal, normalizedChoi, Matrix.vecMulVec_apply, choiVector,
      Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]

end QatlibQuantumEntanglement.Papers.PracticalDist18
