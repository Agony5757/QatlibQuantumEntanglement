module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.QubitBlocks
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trace normalization of the recursive maps

Zwolak and Chruściński, arXiv:1311.2638v1, Eq. (3) and the first
nontrivial member of the family preceding Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RecurWit13

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The step in Eq. (3), in the reference-qubit block convention. The
dimension of the preceding local space is the normalization factor. -/
noncomputable def recursionStep (Ψ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (X : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) : Matrix (Fin 2 × I) (Fin 2 × I) ℂ :=
  ((Fintype.card I : ℂ)⁻¹) • qubitBlocks
    ((block X 1 1).trace • 1) (-(block X 0 1 + Ψ (block X 1 0)))
    (-(block X 1 0 + Ψ (block X 0 1))) ((block X 0 0).trace • 1)

omit [DecidableEq I] in
private theorem trace_eq_block_trace_add (X : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) :
    X.trace = (block X 0 0).trace + (block X 1 1).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, block_apply]

/-- The recursive normalization preserves the trace in each positive dimension. -/
theorem recursionStep_trace [Nonempty I] (Ψ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (X : Matrix (Fin 2 × I) (Fin 2 × I) ℂ) :
    (recursionStep Ψ X).trace = X.trace := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [recursionStep, Matrix.trace_smul, trace_eq_block_trace_add, trace_eq_block_trace_add X,
    block_qubitBlocks_zero_zero, block_qubitBlocks_one_one,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← add_mul, mul_comm _ (Fintype.card I : ℂ), ← mul_assoc, inv_mul_cancel₀ hc, one_mul, add_comm]

/-- The source's first nontrivial map, the two-dimensional reduction. -/
def qubitReduction : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := X.trace • 1 - X
  map_add' X Y := by rw [Matrix.trace_add, add_smul]; abel
  map_smul' c X := by
    change _ = c • (X.trace • 1 - X)
    rw [Matrix.trace_smul, smul_sub, smul_smul, smul_eq_mul]

/-- The explicitly printed two-by-two matrix for the first member. -/
theorem qubitReduction_entries (X : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitReduction X = !![X 1 1, -X 0 1; -X 1 0, X 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitReduction, Matrix.trace, Fin.sum_univ_two, add_sub_cancel_right,
      add_sub_cancel_left]

private theorem qubitReduction_pureState (v : Fin 2 → ℂ) :
    qubitReduction (pureState v) = pureState ![star (v 1), -star (v 0)] := by
  rw [qubitReduction_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureState, Matrix.vecMulVec_apply, mul_comm]

/-- The first map's positivity, established on rank-one pieces of each input. -/
theorem qubitReduction_posSemidef {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosSemidef) :
    (qubitReduction X).PosSemidef := by
  obtain ⟨N, v, rfl⟩ := exists_sum_vecMulVec_of_posSemidef hX
  rw [map_sum]
  apply Matrix.posSemidef_sum
  intro i _
  change (qubitReduction (pureState (v i))).PosSemidef
  rw [qubitReduction_pureState]
  exact Matrix.posSemidef_vecMulVec_self_star _

end QatlibQuantumEntanglement.Papers.RecurWit13
