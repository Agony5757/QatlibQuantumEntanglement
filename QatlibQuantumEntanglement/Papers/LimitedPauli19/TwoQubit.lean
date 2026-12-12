module

public import QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witnesses in the diagonal Pauli measurement space

Riccardi, Chruściński and Macchiavello, arXiv:1901.08102v2,
Eqs. (2), (6)–(8). The even-parity family uses only equal-axis
correlations and local Z means. The normalized isotropic state
gives the threshold 1/3 for the transposed singlet witness.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LimitedPauli19

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open scoped Kronecker

/-- Computational amplitudes of the even Bell family. -/
def evenAmplitude (a b : ℝ) (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0,0) then a else if p = (1,1) then b else 0

/-- A rank-one projector from the first real Bell family uses only
the allowed equal-axis Pauli correlators and the two local Z means. -/
theorem even_family_partialTranspose (a b : ℝ) :
    partialTransposeRef (pureState (evenAmplitude a b)) =
      (((a ^ 2 + b ^ 2) / 4 : ℝ) : ℂ) • (1 + pauliZ ⊗ₖ pauliZ) +
      (((a ^ 2 - b ^ 2) / 4 : ℝ) : ℂ) •
        (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) +
      ((a * b / 2 : ℝ) : ℂ) • (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [evenAmplitude, pureState, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, pauliX, pauliY, pauliZ, Complex.I_mul_I] <;> ring

/-- The literal matrix of Eq. (6), with its printed identity coefficient. -/
noncomputable def printedIsotropic (r : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • 1 + ((r / 2 : ℝ) : ℂ) • pureState (evenAmplitude 1 1)

/-- The corresponding trace-one mixture of white noise and the even Bell projector. -/
noncomputable def isotropic (r : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 - r) / 4 : ℝ) : ℂ) • 1 + ((r / 2 : ℝ) : ℂ) • pureState (evenAmplitude 1 1)

/-- The literal Eq. (6) has trace 1+r. -/
theorem printedIsotropic_trace (r : ℝ) : (printedIsotropic r).trace = ((1 + r : ℝ) : ℂ) := by
  simp [printedIsotropic, Matrix.trace, pureState, evenAmplitude,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The normalized white-noise mixture has trace one. -/
theorem isotropic_trace (r : ℝ) : (isotropic r).trace = 1 := by
  simp [isotropic, Matrix.trace, pureState, evenAmplitude,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The normalized isotropic example is detected exactly above one third. -/
theorem isotropic_detected_iff (r : ℝ) :
    (singletWitness * isotropic r).trace.re < 0 ↔ 1 / 3 < r := by
  have hscore : (singletWitness * isotropic r).trace = (((1 - 3 * r) / 4 : ℝ) : ℂ) := by
    simp [singletWitness, isotropic, Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, pauliX, pauliY, pauliZ,
      pureState, evenAmplitude, Matrix.vecMulVec_apply]
    ring
  rw [hscore, Complex.ofReal_re]
  constructor <;> intro h <;> linarith


/-- Under the literal mixture in Eq. (6), negative expectation occurs
above one half. Rescaling the witness by the positive factor in Eq. (7)
does not change this threshold. -/
theorem printedIsotropic_detected_iff (r : ℝ) :
    (singletWitness * printedIsotropic r).trace.re < 0 ↔ 1 / 2 < r := by
  have hscore : (singletWitness * printedIsotropic r).trace = (((1 - 2 * r) / 4 : ℝ) : ℂ) := by
    simp [singletWitness, printedIsotropic, Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, pauliX, pauliY, pauliZ,
      pureState, evenAmplitude, Matrix.vecMulVec_apply]
    ring
  rw [hscore, Complex.ofReal_re]
  constructor <;> intro h <;> linarith

end QatlibQuantumEntanglement.Papers.LimitedPauli19
