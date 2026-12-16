module

public import QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import QatlibQuantumEntanglement.Papers.SymWit09.Realignment
public import QatlibQuantumEntanglement.Papers.PPTCompose26.Composition.SpecialFamilies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Realignment moment inequalities

Zhang, Jing and Fei, arXiv:2209.05066v1, Theorems 1–3 and Corollary 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RealignMom22

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

variable {I : Type*} [Fintype I]

/-- Positive-order realignment moments in singular-value coordinates. -/
noncomputable def moment (s : I → ℝ) (k : ℕ) : ℝ := ∑ i, s i ^ k

/-- The interpolation inequality in the proof of Theorem 1. It holds for
every finite nonnegative singular-value list. -/
theorem second_sq_le_first_mul_third (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    moment s 2 ^ 2 ≤ moment s 1 * moment s 3 := by
  simpa only [moment, pow_one] using
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := s) (g := fun i => s i ^ 3) (r := fun i => s i ^ 2)
      (fun i _ => hs i) (fun i _ => pow_nonneg (hs i) _) (fun i _ => le_of_eq (by ring))

/-- The first moment bound induces the second-versus-third moment test. -/
theorem second_sq_le_third_of_first_le_one (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hfirst : moment s 1 ≤ 1) : moment s 2 ^ 2 ≤ moment s 3 := by
  have hthird : 0 ≤ moment s 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hs i) _
  calc
    moment s 2 ^ 2 ≤ moment s 1 * moment s 3 := second_sq_le_first_mul_third s hs
    _ ≤ 1 * moment s 3 := mul_le_mul_of_nonneg_right hfirst hthird
    _ = moment s 3 := one_mul _

/-- The corrected centered bound from the enhanced realignment bound. The
coefficient is the square root of the product of the two purity defects. -/
theorem centered_second_sq_le_sqrt_mul_third (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (a b : ℝ) (hfirst : moment s 1 ≤ Real.sqrt (a * b)) :
    moment s 2 ^ 2 ≤ Real.sqrt (a * b) * moment s 3 := by
  have hthird : 0 ≤ moment s 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hs i) _
  exact (second_sq_le_first_mul_third s hs).trans (mul_le_mul_of_nonneg_right hfirst hthird)

/-- The source's two finite Hankel families, with shifts zero and one. The
quadratic form is a finite sum of squared polynomials with nonnegative weights. -/
theorem hankel_quadratic_nonneg (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (k shift : ℕ) (v : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * moment s (i.val + j.val + shift) * v j := by
  have hweight : 0 ≤ ∑ a, s a ^ shift * (∑ i, v i * s a ^ i.val) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg (hs a) _) (sq_nonneg _)
  have hexpand : (∑ i, ∑ j, v i * moment s (i.val + j.val + shift) * v j) =
      ∑ a, s a ^ shift * (∑ i, v i * s a ^ i.val) ^ 2 := by
    simp only [moment, Finset.mul_sum, Finset.sum_mul, pow_two]
    calc
      (∑ i : Fin k, ∑ j : Fin k, ∑ a : I, v i * s a ^ (i.val + j.val + shift) * v j) =
          ∑ i : Fin k, ∑ a : I, ∑ j : Fin k, v i * s a ^ (i.val + j.val + shift) * v j := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : I, ∑ i : Fin k, ∑ j : Fin k, v i * s a ^ (i.val + j.val + shift) * v j :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add, pow_add]
        ring
  rw [hexpand]
  exact hweight

section MatrixMoments

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The paper's moments for a realigned matrix, via the positive square
root of its Gram matrix. This also handles rectangular realignments. -/
noncomputable def matrixMoment (R : Matrix I J ℂ) (k : ℕ) : ℝ :=
  ((CFC.sqrt (Rᴴ * R) ^ k).trace).re

private theorem matrixMoment_eq_spectral (R : Matrix I J ℂ) (k : ℕ) :
    matrixMoment R k =
      moment (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Rᴴ * R))).isHermitian.eigenvalues k := by
  let A := CFC.sqrt (Rᴴ * R)
  let hA : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hspec : A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i => (hA.eigenvalues i : ℂ)) := hA.spectral_theorem
  change (trace (A ^ k)).re = moment hA.eigenvalues k
  conv_lhs => rw [hspec, ← map_pow]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [moment, ← Complex.ofReal_pow]

/-- The first matrix moment is the realignment trace norm. -/
theorem matrixMoment_one (R : Matrix I J ℂ) : matrixMoment R 1 = R.traceNorm := by
  rw [matrixMoment, pow_one]
  rfl

/-- Theorem 1 applied directly to a realigned matrix meeting the CCNR bound. -/
theorem matrixMoment_second_sq_le_third_of_traceNorm_le_one (R : Matrix I J ℂ)
    (hR : R.traceNorm ≤ 1) : matrixMoment R 2 ^ 2 ≤ matrixMoment R 3 := by
  rw [matrixMoment_eq_spectral, matrixMoment_eq_spectral]
  apply second_sq_le_third_of_first_le_one
  · exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Rᴴ * R))).eigenvalues_nonneg
  · rw [← matrixMoment_eq_spectral, matrixMoment_one]
    exact hR

/-- The matching trace-power formula when a particular realignment is
positive semidefinite. -/
theorem matrixMoment_eq_trace_pow_of_posSemidef (R : Matrix J J ℂ)
    (hR : R.PosSemidef) (k : ℕ) : matrixMoment R k = ((R ^ k).trace).re := by
  rw [matrixMoment, hR.isHermitian.eq]
  have hp := R.posSemidef_conjTranspose_mul_self
  rw [hR.isHermitian.eq] at hp
  have hr : CFC.sqrt (R * R) = R :=
    (CFC.sqrt_eq_iff _ _ hp.nonneg hR.nonneg).mpr rfl
  rw [hr]

end MatrixMoments

open QatlibQuantumEntanglement.Papers.SymWit09 (realign)

def ketProjection (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun j => if j = i then 1 else 0

/-- The half-half mixture of the computational-basis product projections.
Its two reduced states are the half-identity. -/
noncomputable def correlatedBits : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (ketProjection 0 ⊗ₖ ketProjection 0 + ketProjection 1 ⊗ₖ ketProjection 1)

/-- The marginal of the equiprobable correlated-bit pair. -/
noncomputable def correlatedMarginal : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1

/-- Ordinary preferred-basis realignment after subtracting the product marginals. -/
noncomputable def centeredCorrelatedRealignment : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  realign (correlatedBits - (correlatedMarginal ⊗ₖ correlatedMarginal))

private def phaseEntries (ij : Fin 2 × Fin 2) : ℂ :=
  if ij = (0, 0) then 1 else if ij = (1, 1) then -1 else 0

private theorem centeredCorrelatedRealignment_eq :
    centeredCorrelatedRealignment = (1 / 4 : ℂ) • vecMulVec phaseEntries (star phaseEntries) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [centeredCorrelatedRealignment, realign, correlatedBits, correlatedMarginal,
      ketProjection, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, phaseEntries, Prod.ext_iff, Fin.reduceFinMk]

private theorem phaseEntries_dot : star phaseEntries ⬝ᵥ phaseEntries = (2 : ℂ) := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, phaseEntries]

private theorem centered_trace : centeredCorrelatedRealignment.trace = (1 / 2 : ℂ) := by
  rw [centeredCorrelatedRealignment_eq, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm phaseEntries, phaseEntries_dot]
  norm_num

private theorem centered_square :
    centeredCorrelatedRealignment * centeredCorrelatedRealignment = (1 / 2 : ℂ) • centeredCorrelatedRealignment := by
  rw [centeredCorrelatedRealignment_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec,
    phaseEntries_dot, Matrix.vecMulVec_smul, smul_smul, smul_smul, smul_smul]
  norm_num

/-- On the exact centered realignment of the correlated-bit mixture,
the second and third singular-value moments are 1/4 and 1/8. -/
theorem centeredCorrelatedRealignment_moment_two_three :
    matrixMoment centeredCorrelatedRealignment 2 = 1 / 4 ∧
      matrixMoment centeredCorrelatedRealignment 3 = 1 / 8 := by
  have hR : centeredCorrelatedRealignment.PosSemidef := by
    rw [centeredCorrelatedRealignment_eq]
    apply (Matrix.posSemidef_vecMulVec_self_star _).smul
    norm_num [Complex.nonneg_iff]
  constructor
  · rw [matrixMoment_eq_trace_pow_of_posSemidef _ hR, pow_two, centered_square, Matrix.trace_smul,
      centered_trace, smul_eq_mul]
    norm_num
  · rw [matrixMoment_eq_trace_pow_of_posSemidef _ hR, pow_succ, pow_two, centered_square,
      Matrix.smul_mul, centered_square, smul_smul, Matrix.trace_smul, centered_trace]
    norm_num

/-- Both reduced states of the classically correlated separable pair are
the same half-identity. The second partial trace uses the reversed factor order. -/
theorem correlatedBits_marginals :
    Qatlib.Papers.PPTCompose26.Composition.partialTraceSys correlatedBits = correlatedMarginal ∧
    Qatlib.Papers.PPTCompose26.Composition.partialTraceSys
      (correlatedBits.submatrix Prod.swap Prod.swap) = correlatedMarginal := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Qatlib.Papers.PPTCompose26.Composition.partialTraceSys,
      Qatlib.Foundations.PPTMatrix.OperatorCones.block, Matrix.trace, Fin.sum_univ_two, correlatedBits,
      correlatedMarginal, ketProjection, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      Matrix.one_fin_two]

/-- The printed Corollary 1 omits the square root. The exact centered
realignment of the separable correlated pair violates its printed bound. -/
theorem correlatedBits_violates_printed_centered_bound :
    let a := 1 - (((correlatedMarginal ^ 2).trace).re)
    a * a * matrixMoment centeredCorrelatedRealignment 3 <
      matrixMoment centeredCorrelatedRealignment 2 ^ 2 := by
  obtain ⟨h2, h3⟩ := centeredCorrelatedRealignment_moment_two_three
  have hpurity : ((correlatedMarginal ^ 2).trace).re = 1 / 2 := by
    rw [pow_two, correlatedMarginal, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, Matrix.trace_smul, Matrix.trace_one]
    norm_num [Fintype.card_fin]
  dsimp only
  rw [hpurity, h2, h3]
  norm_num

end QatlibQuantumEntanglement.Papers.RealignMom22
