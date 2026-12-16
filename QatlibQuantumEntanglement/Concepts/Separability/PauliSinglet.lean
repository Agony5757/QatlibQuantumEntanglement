module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The Pauli expansion of the transposed singlet projector

The same two-qubit witness occurs in limited Pauli measurements and in
the reduced-state analysis of XY spin chains.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder Kronecker

/-- The antisymmetric computational amplitudes before normalization. -/
def singletAmplitude (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The normalized singlet projector. -/
noncomputable def singletProjector : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 / 2 : ℝ) : ℂ)) • pureState singletAmplitude

/-- The Pauli expression with the sign change on the Y correlation from
transposing one factor. -/
noncomputable def singletWitness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • (1 - pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ)

/-- The witness is exactly the partial transpose of the trace-one projector. -/
theorem partialTranspose_singletProjector :
    partialTransposeRef singletProjector = singletWitness := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletProjector, singletWitness, singletAmplitude, pureState,
      Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      pauliX, pauliY, pauliZ, Complex.I_mul_I]

/-- The transpose of the singlet projector pairs nonnegatively with all PPT
operators, including subnormalized inputs. -/
theorem singletWitness_nonnegative_of_ppt
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : (partialTransposeRef ρ).PosSemidef) : 0 ≤ (singletWitness * ρ).trace := by
  rw [← partialTranspose_singletProjector, ← trace_mul_partialTranspose
    (partialTransposeRef singletProjector) ρ, partialTransposeRef_involutive]
  apply trace_mul_posSemidef_nonneg _ hρ
  exact (Matrix.posSemidef_vecMulVec_self_star singletAmplitude).smul
    (Complex.zero_le_real.mpr (by norm_num))

end QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
