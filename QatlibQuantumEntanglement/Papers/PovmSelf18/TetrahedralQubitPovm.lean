module

public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The tetrahedral qubit SIC measurement

ArXiv:1811.12712v2, Eqs. (4) and (14).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PovmSelf18

open Matrix
open scoped ComplexOrder
open QatlibQuantumEntanglement.Papers.FullBloch25 (observable)

abbrev QubitOp := Matrix (Fin 2) (Fin 2) ℂ

/-- The four oriented unit Bloch vectors in Eq. (14). -/
noncomputable def direction (i : Fin 4) (k : Fin 3) : ℝ :=
  (![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]] i k : ℝ) / Real.sqrt 3

/-- A SIC effect with the source weight one quarter. -/
noncomputable def effect (i : Fin 4) : QubitOp :=
  (1/4 : ℂ) • (1 + observable (direction i))

private theorem direction_pair (i j : Fin 4) :
    (∑ k, direction i k * direction j k) = if i = j then 1 else -1/3 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases i <;> fin_cases j <;>
    norm_num [direction, Fin.sum_univ_three] <;> field_simp <;> nlinarith only [h]

private theorem observable_hermitian (v : Fin 3 → ℝ) : (observable v)ᴴ = observable v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [observable, Matrix.conjTranspose_apply, Complex.conj_I, sub_eq_add_neg]

private theorem observable_square (v : Fin 3 → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    observable v * observable v = 1 := by
  have hr : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hv
  have hc : (v 0 : ℂ)^2 + (v 1 : ℂ)^2 + (v 2 : ℂ)^2 = 1 := by exact_mod_cast hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [observable, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  all_goals rw [Complex.I_sq]
  all_goals linear_combination hc

/-- The effects have the tetrahedral Bloch overlap specified in Eq. (14). -/
theorem tetrahedral_overlap (i j : Fin 4) (h : i ≠ j) :
    (∑ k, direction i k * direction j k) = -1/3 := by
  rw [direction_pair, ite_eq_right h]

/-- Each ideal effect is positive semidefinite and its square is
one half of the effect. -/
theorem positive_effect (i : Fin 4) :
    (effect i).PosSemidef ∧ effect i * effect i = (1/2 : ℂ) • effect i := by
  have hd : ∑ k, (direction i k)^2 = 1 := by
    simpa [pow_two] using direction_pair i i
  have hs := observable_square (direction i) hd
  have hg : (effect i)ᴴ = effect i := by
    simp [effect, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      observable_hermitian]
  have he : effect i * effect i = (1/2 : ℂ) • effect i := by
    simp only [effect, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
      Matrix.mul_add, one_mul, mul_one, hs]
    module
  refine ⟨?_, he⟩
  have h := (Matrix.posSemidef_conjTranspose_mul_self (effect i)).smul
    (a := (2 : ℂ)) (by norm_num [Complex.le_def])
  rw [hg, he, smul_smul] at h
  convert h using 1
  norm_num

/-- The four tetrahedral effects resolve the identity. -/
theorem resolution_identity : (∑ i, effect i) = (1 : QubitOp) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [effect, observable, direction, Matrix.sum_apply, Fin.sum_univ_four] <;> ring

end QatlibQuantumEntanglement.Papers.PovmSelf18
