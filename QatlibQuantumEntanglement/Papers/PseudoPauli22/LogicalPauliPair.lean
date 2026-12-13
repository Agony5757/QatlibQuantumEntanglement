module

public import QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pseudo-Pauli matrices for a two-qubit logical subspace

The Bell-pair logical basis and three identities in arXiv:2210.10977v1,
Eqs. (1)–(3).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PseudoPauli22

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open scoped Kronecker

/-- Computational index of the two physical qubits. -/
abbrev Pair := Fin 2 × Fin 2

/-- Unnormalized amplitudes of the source logical zero. -/
def evenAmplitude (p : Pair) : ℂ := if p.1 = p.2 then 1 else 0

/-- Source logical zero projector. -/
noncomputable def logicalZero : Matrix Pair Pair ℂ := (1 / 2 : ℂ) • pureState evenAmplitude

/-- Source logical X on the span of the even Bell ket and singlet. -/
noncomputable def logicalX : Matrix Pair Pair ℂ :=
  (1 / 2 : ℂ) • (vecMulVec evenAmplitude (star singletAmplitude) +
    vecMulVec singletAmplitude (star evenAmplitude))

/-- Source logical Y on the two Bell kets. -/
noncomputable def logicalY : Matrix Pair Pair ℂ :=
  (Complex.I / 2) • (vecMulVec singletAmplitude (star evenAmplitude) -
    vecMulVec evenAmplitude (star singletAmplitude))

/-- The logical Z is the difference of the orthogonal Bell projectors. -/
noncomputable def logicalZ : Matrix Pair Pair ℂ := logicalZero - singletProjector

/-- Physical two-site Pauli expression for the source logical X. -/
theorem logicalX_eq_pauli :
    logicalX = (1 / 2 : ℂ) • (pauliZ ⊗ₖ pauliX - pauliX ⊗ₖ pauliZ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [logicalX, evenAmplitude, singletAmplitude, vecMulVec_apply, kroneckerMap_apply,
      pauliZ, pauliX, Prod.mk.injEq]

/-- Physical Pauli expression for logical Y under the source sign. -/
theorem logicalY_eq_pauli :
    logicalY = (1 / 2 : ℂ) •
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliY - pauliY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [logicalY, evenAmplitude, singletAmplitude, vecMulVec_apply, kroneckerMap_apply,
      Matrix.one_apply, pauliY, Prod.mk.injEq] <;> ring

/-- Physical correlation expression for the source logical Z. -/
theorem logicalZ_eq_pauli :
    logicalZ = (1 / 2 : ℂ) • (pauliZ ⊗ₖ pauliZ + pauliX ⊗ₖ pauliX) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [logicalZ, logicalZero, singletProjector, evenAmplitude, singletAmplitude, pureState,
      vecMulVec_apply, kroneckerMap_apply, pauliZ, pauliX, Prod.mk.injEq]

private theorem even_dot_even : star evenAmplitude ⬝ᵥ evenAmplitude = 2 := by
  norm_num [dotProduct, evenAmplitude, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem singlet_dot_singlet : star singletAmplitude ⬝ᵥ singletAmplitude = 2 := by
  norm_num [dotProduct, singletAmplitude, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]

private theorem even_dot_singlet : star evenAmplitude ⬝ᵥ singletAmplitude = 0 := by
  norm_num [dotProduct, evenAmplitude, singletAmplitude, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]

private theorem singlet_dot_even : star singletAmplitude ⬝ᵥ evenAmplitude = 0 := by
  norm_num [dotProduct, evenAmplitude, singletAmplitude, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq]

/-- On the ambient four-dimensional space the square of logical X
is the projector onto its two-dimensional code space. -/
theorem logicalX_square :
    logicalX * logicalX = logicalZero + singletProjector := by
  simp only [logicalX, logicalZero, singletProjector, pureState, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.vecMulVec_mul_vecMulVec, even_dot_even,
    singlet_dot_singlet, even_dot_singlet, singlet_dot_even, zero_smul, smul_add,
    smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, add_zero]
  norm_num [Complex.ofReal_div]
  ring

end QatlibQuantumEntanglement.Papers.PseudoPauli22
