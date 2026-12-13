module

public import QatlibQuantumEntanglement.Papers.ContextRobust18.KcbsPentagon
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum

/-!
# Single-system KCBS reference projectors and their handle probability

ArXiv:2203.09003v1, §II B, Assumption 1 and Eq. (II.1).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SingleKcbs22

open Matrix
open QatlibQuantumEntanglement.Papers.ContextRobust18 (event)

abbrev Qutrit := Matrix (Fin 3) (Fin 3) ℝ

/-- The rank-one event projector in the single-system reference. -/
noncomputable def projector (i : Fin 5) : Qutrit := Matrix.vecMulVec (event i) (event i)

/-- The nonzero-outcome effects are Hermitian and repeatable. -/
theorem projector_hermitian_idempotent (i : Fin 5) :
    (projector i).IsHermitian ∧ projector i * projector i = projector i := by
  have hu := QatlibQuantumEntanglement.Papers.ContextRobust18.event_unit i
  constructor
  · ext a b
    simp [projector, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · rw [projector, Matrix.vecMulVec_mul_vecMulVec]
    have h : event i ⬝ᵥ event i = 1 := hu
    simp [h]

/-- Consecutive ideal events have zero product, including the wraparound
edge. -/
theorem neighboring_projectors_orthogonal (i : Fin 5) :
    projector i * projector (i+1) = 0 := by
  have h : event i ⬝ᵥ event (i+1) = 0 :=
    QatlibQuantumEntanglement.Papers.ContextRobust18.adjacent_orthogonal i
  simp [projector, Matrix.vecMulVec_mul_vecMulVec, h]

/-- The ideal state is the computational basis handle in coordinate two. -/
def handle : Qutrit := Matrix.single 2 2 1

/-- The five Born probabilities of the ideal experiment sum to the
KCBS value in Eq. (II.1). -/
theorem reference_born_sum :
    (∑ i, (projector i * handle).trace) = Real.sqrt 5 := by
  have h (i : Fin 5) : (projector i * handle).trace = (event i 2)^2 := by
    norm_num [handle, projector, Matrix.trace, Matrix.mul_apply, Matrix.single_apply,
      Matrix.vecMulVec_apply, mul_ite, Fin.sum_univ_three, pow_two]
  simp only [h, QatlibQuantumEntanglement.Papers.ContextRobust18.reference_value]

end QatlibQuantumEntanglement.Papers.SingleKcbs22
