module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The trace minimization in diagonal correlation coordinates

Jafarizadeh and Mahdian, arXiv:0911.2307v1, Eqs. (3.20)–(3.23).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RelativWit09

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem diagonal_entry_abs_le_one (O : Matrix I I ℝ) (hO : Oᵀ * O = 1) (i : I) :
    |O i i| ≤ 1 := by
  have hs := congrFun (congrFun hO i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ← pow_two] at hs
  have hb : O i i ^ 2 ≤ ∑ j, O j i ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (O j i)) (Finset.mem_univ i)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  simpa [hs] using hb

/-- The optimizer of the trace score for a real diagonal correlation
matrix has the source nuclear-norm score and is attained by a sign matrix. -/
theorem diagonalWitness_min (a : I → ℝ) :
    IsLeast {r : ℝ | ∃ O : Matrix I I ℝ, Oᵀ * O = 1 ∧ r = 1 + (O * diagonal a).trace}
      (1 - ∑ i, |a i|) := by
  constructor
  · let q (i : I) : ℝ := if 0 ≤ a i then -1 else 1
    refine ⟨diagonal q, ?_, ?_⟩
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst j
        by_cases ha : 0 ≤ a i <;> norm_num [q, ha]
      · simp [h]
    · have he (i : I) : q i * a i = -|a i| := by
        by_cases h : 0 ≤ a i
        · simp [q, h, abs_of_nonneg h]
        · simp [q, h, abs_of_neg (lt_of_not_ge h)]
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      change _ = 1 + ∑ i, q i * a i
      simp_rw [he, Finset.sum_neg_distrib, sub_eq_add_neg]
  · rintro _ ⟨O, hO, rfl⟩
    have hb (i : I) : -|a i| ≤ O i i * a i := by
      rcases abs_le.mp (diagonal_entry_abs_le_one O hO i) with ⟨hl, hu⟩
      by_cases h : 0 ≤ a i
      · rw [abs_of_nonneg h, ← neg_one_mul]
        exact mul_le_mul_of_nonneg_right hl h
      · rw [abs_of_neg (lt_of_not_ge h), neg_neg]
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hu (le_of_not_ge h)
    have hs : ∑ i, -|a i| ≤ ∑ i, O i i * a i := Finset.sum_le_sum fun i _ => hb i
    simp only [Finset.sum_neg_distrib] at hs
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    linarith

end QatlibQuantumEntanglement.Papers.RelativWit09
