module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Four trusted qubit inputs determine a measurement effect

ArXiv:1911.09395v1, §§II–III and Appendix B, the finite
tomographically complete input condition.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TrustedInput19

/-- The computational basis inputs and the two Pauli superposition inputs. -/
noncomputable def input : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1,0;0,0], !![0,0;0,1], !![1/2,1/2;1/2,1/2],
    !![1/2,-Complex.I/2;Complex.I/2,1/2]]

/-- The linear probe value of a finite effect on a trusted input. -/
noncomputable def probe (F : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 4) : ℂ :=
  (F * input i).trace

/-- The four input states each have the required unit trace. -/
theorem input_trace (i : Fin 4) : (input i).trace = 1 := by
  fin_cases i <;> norm_num [input, Matrix.trace, Fin.sum_univ_two]

/-- Equal probe values on these four trusted states imply equality of the
full complex matrix, including both off-diagonal entries. -/
theorem probe_injective : Function.Injective probe := by
  intro F G h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  norm_num [probe, input, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂ h₃
  have hsum : F 0 1 + F 1 0 = G 0 1 + G 1 0 := by
    linear_combination 2*h₂ - h₀ - h₁
  have hprod : (F 0 1 - F 1 0 - (G 0 1 - G 1 0)) * Complex.I = 0 := by
    linear_combination 2*h₃ - h₀ - h₁
  have hd := (mul_eq_zero.mp hprod).resolve_right Complex.I_ne_zero
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · change F 0 1 = G 0 1
    linear_combination hsum/2 + hd/2
  · change F 1 0 = G 1 0
    linear_combination hsum/2 - hd/2
  · exact h₁

end QatlibQuantumEntanglement.Papers.TrustedInput19
