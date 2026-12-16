module

public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The exact four blocks of the ideal Bell projector

ArXiv:2409.04347v3, Eq. (20).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoQubitRob24

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.FullBloch25 (observable)

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- The matrix unit of the explicit one-qubit block. -/
def unit (i j : Fin 2) : Qubit := Matrix.single i j 1

/-- The four device blocks in the Bell projector formula. -/
noncomputable def blockOperator (Z X : Qubit) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1/2 : ℂ) • (1+Z)) ⊗ₖ unit 0 0 +
  ((1/2 : ℂ) • (X-X*Z)) ⊗ₖ unit 0 1 +
  ((1/2 : ℂ) • (X-Z*X)) ⊗ₖ unit 1 0 +
  ((1/2 : ℂ) • (1-Z)) ⊗ₖ unit 1 1

/-- Substituting the actual Pauli settings gives the unnormalized
identity-channel Choi matrix, with Bell vector |00⟩ + |11⟩. -/
theorem ideal_blocks :
    blockOperator (observable ![0,0,1]) (observable ![1,0,0]) =
      (2 : ℂ) • maximallyEntangledProjector (I := Fin 2) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [blockOperator, unit, observable, maximallyEntangledProjector,
      Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply,
      Fin.sum_univ_two, pureState, Matrix.vecMulVec_apply]

/-- Tracing the output of the identity-channel Choi matrix gives
the identity on its two-dimensional input, as required for trace preservation. -/
theorem ideal_blocks_partialTrace :
    PartialTrace (blockOperator (observable ![0,0,1]) (observable ![1,0,0])) = 1 := by
  rw [ideal_blocks]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PartialTrace, maximallyEntangledProjector, pureState, Matrix.vecMulVec_apply,
      Fin.sum_univ_two]

end QatlibQuantumEntanglement.Papers.TwoQubitRob24
