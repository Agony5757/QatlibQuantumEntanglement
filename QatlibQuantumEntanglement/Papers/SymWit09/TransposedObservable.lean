module

public import QatlibQuantumEntanglement.Papers.SymWit09.Correlation
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

/-!
# Transposed-observable counterexample

The tensor square of the positive-Y qubit state has symmetric support
and a positive partial transpose. Its Pauli-Y correlation with the first
observable transposed is minus one, giving a counterexample to
Observation 3 of [TothGuhne2009].
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SymWit09

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped Kronecker ComplexOrder

/-- The unnormalized local state with amplitudes one and i. -/
noncomputable def phaseKet : QState (Fin 2) := ![1, Complex.I]

/-- The projector onto the normalized tensor square of the plus-Y ket. -/
noncomputable def phaseProductState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • outerProduct (TensorState phaseKet phaseKet)

/-- The Pauli Y observable. -/
noncomputable def imaginaryPauli : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- The state is trace one, positive, supported on the symmetric
subspace, and PPT. -/
theorem phaseProductState_symmetric_ppt :
    phaseProductState.PosSemidef ∧ phaseProductState.trace = 1 ∧
      (∀ p q, phaseProductState p.swap q = phaseProductState p q) ∧
      (partialTransposeFirst phaseProductState).PosSemidef := by
  refine ⟨(outerProduct_posSemidef _).smul ?_, ?_, ?_, ?_⟩
  · norm_num [Complex.nonneg_iff]
  · norm_num [phaseProductState, trace_smul, Matrix.trace, outerProduct_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, phaseKet, tensorState_apply, map_mul, Complex.I_mul_I]
  · rintro ⟨i, j⟩ q
    simp [phaseProductState, Matrix.smul_apply, outerProduct_apply, tensorState_apply, mul_comm]
  · have h :
        partialTransposeFirst phaseProductState =
          (1 / 4 : ℂ) • outerProduct (TensorState (star phaseKet) phaseKet) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp [phaseProductState, partialTransposeFirst, outerProduct_apply, tensorState_apply,
        ← starRingEnd_apply]
      ring
    rw [h]
    exact (outerProduct_posSemidef _).smul (by norm_num [Complex.nonneg_iff])

/-- For the Pauli Y observable, the transposed-observable expectation
in Observation 3 is minus one on this symmetric PPT state. -/
theorem phaseProductState_transposed_observable_counterexample :
    imaginaryPauli.IsHermitian ∧ (phaseProductState * (imaginaryPauli.transpose ⊗ₖ imaginaryPauli)).trace.re = -1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [imaginaryPauli, Matrix.conjTranspose_apply, RCLike.star_def]
  · norm_num [phaseProductState, imaginaryPauli, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, outerProduct_apply,
      tensorState_apply, phaseKet, map_mul, Complex.I_mul_I, Complex.div_re, Complex.mul_re,
      Complex.mul_im, Complex.normSq_apply]

end QatlibQuantumEntanglement.Papers.SymWit09
