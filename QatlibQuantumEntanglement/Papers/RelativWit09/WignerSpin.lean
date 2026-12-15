module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureDefs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin factors of a finite momentum boost

Jafarizadeh and Mahdian, arXiv:0911.2307v1, Eq. (2.2) and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RelativWit09

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring

/-- The real spin axis written in the Pauli basis. -/
def spinAxis (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (x : ℂ) • pauliX + (y : ℂ) • pauliY + (z : ℂ) • pauliZ

/-- Eq. (A-iii), with the sine already multiplied into the spin axis. -/
def wignerSpin (c x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (c : ℂ) • 1 + Complex.I • spinAxis x y z

private theorem spinAxis_hermitian (x y z : ℝ) : (spinAxis x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinAxis, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private theorem spinAxis_square (x y z : ℝ) :
    spinAxis x y z * spinAxis x y z =
      (↑(x ^ 2 + y ^ 2 + z ^ 2) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinAxis, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The Appendix A normalization makes the spin factor unitary. -/
theorem wignerSpin_mem_unitaryGroup (c x y z : ℝ)
    (h : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    wignerSpin c x y z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, wignerSpin,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, (spinAxis_hermitian x y z).eq,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    spinAxis_square, neg_mul, one_mul, ← Complex.ofReal_mul]
  have hsw : (c : ℂ) * -Complex.I = -(Complex.I * (c : ℂ)) := by ring
  have hi (r : ℂ) : Complex.I * -(Complex.I * r) = r := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I]
    simp
  rw [hsw, hi, neg_smul]
  have he : c * c + (x ^ 2 + y ^ 2 + z ^ 2) = 1 := by nlinarith
  calc
    _ = (↑(c * c) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (↑(x ^ 2 + y ^ 2 + z ^ 2) : ℂ) • 1 := by abel
    _ = 1 := by rw [← add_smul, ← Complex.ofReal_add, he, Complex.ofReal_one, one_smul]

/-- The four spin–momentum Bell columns of Eq. (2.2), in the flattened
computational order. -/
noncomputable def bellColumns : Matrix (Fin 4) (Fin 4) ℂ :=
  (↑((Real.sqrt 2)⁻¹) : ℂ) • !![1, 1, 0, 0; 0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0]

/-- The four single-particle Bell kets are orthonormal. -/
theorem bellColumns_orthonormal : bellColumnsᴴ * bellColumns = 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 0, 0; 0, 0, 1, -1; 0, 0, 1, 1; 1, -1, 0, 0]
  have hp : Mᴴ * M = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
        Matrix.one_apply, Complex.star_def]
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  change ((↑((Real.sqrt 2)⁻¹) : ℂ) • M)ᴴ * ((↑((Real.sqrt 2)⁻¹) : ℂ) • M) = 1
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hp, smul_smul, ← Complex.ofReal_mul, ← pow_two, hs]
  norm_num

end QatlibQuantumEntanglement.Papers.RelativWit09
