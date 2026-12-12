module

public import QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The nearest-neighbor PPT witness for the XY chain

Iglói and Tóth, arXiv:2207.04842v4, Eqs. (51)–(66). The
reflection-symmetric two-site density matrix has a partial-transpose
eigenvector in the odd parity block. The Pauli correlation identity
also fixes the normalization of the even coherence.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.XYWitness22

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open scoped ComplexOrder Kronecker

/-- Equation (51) with equal middle diagonal entries as in Eq. (52). -/
def twoSiteMatrix (a b d w z : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q =>
    if p = q then
      if p.1 ≠ p.2 then b else if p.1 = 0 then a else d
    else if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then
      if p.1 = p.2 then w else z
    else 0

/-- The partial transpose exchanges the real antidiagonal coherences,
as in Eq. (55). -/
theorem partialTranspose_twoSiteMatrix (a b d w z : ℝ) :
    partialTransposeRef (twoSiteMatrix a b d w z) = twoSiteMatrix a b d z w := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- The odd-block antisymmetric ket has eigenvalue b − w, as in Eq. (58). -/
theorem odd_partialTranspose_eigenvector (a b d w z : ℝ) :
    partialTransposeRef (twoSiteMatrix a b d w z) *ᵥ singletAmplitude =
      ((b - w : ℝ) : ℂ) • singletAmplitude := by
  rw [partialTranspose_twoSiteMatrix]
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [twoSiteMatrix, singletAmplitude, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- The Pauli witness of Eq. (66) measures the odd-block eigenvalue. -/
theorem singletWitness_expectation (a b d w z : ℝ) :
    (singletWitness * twoSiteMatrix a b d w z).trace = ((b - w : ℝ) : ℂ) := by
  simp [singletWitness, twoSiteMatrix, Matrix.trace, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pauliX, pauliY, pauliZ, Matrix.one_apply]
  ring

/-- A negative odd-block value rules out positivity of the partial transpose. -/
theorem not_ppt_of_even_coherence (a b d w z : ℝ) (h : b < w) :
    ¬ (partialTransposeRef (twoSiteMatrix a b d w z)).PosSemidef := by
  intro hp
  have hs := singletWitness_nonnegative_of_ppt hp
  rw [singletWitness_expectation, Complex.zero_le_real] at hs
  linarith

/-- Equation (60) on the finite two-site matrix. -/
theorem pauli_difference_eq_four_mul_coherence (a b d w z : ℝ) :
    (((pauliX ⊗ₖ pauliX) - (pauliY ⊗ₖ pauliY)) * twoSiteMatrix a b d w z).trace =
      ((4 * w : ℝ) : ℂ) := by
  simp [twoSiteMatrix, Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, pauliX, pauliY]
  ring

/-- Combining Eq. (15) with the trace expectation in Eq. (60) forces
the even coherence to equal −gs / 2. -/
theorem even_coherence_from_correlations (a b d w z gc gs : ℝ)
    (h : (((pauliX ⊗ₖ pauliX) - (pauliY ⊗ₖ pauliY)) * twoSiteMatrix a b d w z).trace =
      (((gc - gs) - (gc + gs) : ℝ) : ℂ)) :
    w = -gs / 2 := by
  rw [pauli_difference_eq_four_mul_coherence] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  linarith

end QatlibQuantumEntanglement.Papers.XYWitness22
