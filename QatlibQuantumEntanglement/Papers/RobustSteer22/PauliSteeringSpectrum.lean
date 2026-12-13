module

public import QatlibQuantumEntanglement.Papers.AntiScale26.AnticommutingSums
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The three-Pauli local hidden-state steering operator

ArXiv:2210.11243v2, Eqs. (2)–(3), with three trusted Pauli directions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RobustSteer22

open Matrix

/-- The three Pauli directions of the trusted qubit. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]

/-- The signed finite steering operator for a deterministic response table. -/
noncomputable def operator (b : Fin 3 → Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, ((if b i then 1 else -1) / 3 : ℝ) • pauli i

private theorem pauli_squares (i : Fin 3) : pauli i * pauli i = 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem pauli_anti (i j : Fin 3) (h : i ≠ j) : pauli i * pauli j + pauli j * pauli i = 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two] at *

/-- Every deterministic sign combination has precisely the same square. -/
theorem operator_square (b : Fin 3 → Bool) :
    operator b * operator b = (1 / 3 : ℝ) • 1 := by
  unfold operator
  rw [QatlibQuantumEntanglement.Papers.AntiScale26.weighted_square
    pauli (fun i => (if b i then 1 else -1) / 3) Finset.univ pauli_squares pauli_anti]
  congr 1
  have h (i : Fin 3) : (((if b i then 1 else -1) / 3 : ℝ))^2 = 1/9 := by
    cases b i <;> norm_num
  norm_num [h]

/-- Any real eigenvalue of a deterministic three-axis steering operator
has the common squared magnitude. -/
theorem eigenvalue_sq (b : Fin 3 → Bool) (v : Fin 2 → ℂ) (hneq : v ≠ 0)
    (l : ℝ) (h : operator b *ᵥ v = l • v) : l^2 = 1/3 := by
  have step : (l^2 : ℝ) • v = (1/3 : ℝ) • v := by
    calc
      _ = operator b *ᵥ (operator b *ᵥ v) := by
        rw [h, Matrix.mulVec_smul, h, smul_smul, pow_two]
      _ = (operator b * operator b) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = _ := by rw [operator_square, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hz : (l^2 - 1/3 : ℝ) • v = 0 := by rw [sub_smul, step, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hneq)

end QatlibQuantumEntanglement.Papers.RobustSteer22
