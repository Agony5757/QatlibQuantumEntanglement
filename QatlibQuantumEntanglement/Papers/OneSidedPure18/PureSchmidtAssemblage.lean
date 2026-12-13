module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact qubit assemblage for a real Schmidt pair

ArXiv:1803.03213v2, Eq. (1) and the pure two-qubit reference in §III.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OneSidedPure18

/-- The unnormalized conditional amplitude of Bob given Alice's real outcome vector. -/
noncomputable def postAmplitude (c s : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![c * u 0, s * u 1]

/-- Bob's subnormalized conditional operator for Alice's rank-one effect. -/
noncomputable def conditioned (c s : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (postAmplitude c s u) (postAmplitude c s u)

/-- The complementary outcome produces the same marginal diagonal for every
normalized real input basis. -/
theorem complementary_marginal (c s x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    conditioned c s ![x,y] + conditioned c s ![-y,x] = !![c^2,0;0,s^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conditioned, postAmplitude, Matrix.vecMulVec_apply]
  · linear_combination c^2 * h
  · ring
  · ring
  · linear_combination s^2 * h

/-- A real rank-one test on Bob gives the square of the overlap with Bob's
conditional amplitude, by evaluating the actual trace. -/
theorem joint_probability (c s : ℝ) (u v : Fin 2 → ℝ) :
    (conditioned c s u * Matrix.vecMulVec v v).trace =
      (c * u 0 * v 0 + s * u 1 * v 1) ^ 2 := by
  simp [conditioned, postAmplitude, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMulVec_apply]
  ring

/-- The trace of Alice's chosen conditional output is its Born mass. -/
theorem outcome_mass (c s : ℝ) (u : Fin 2 → ℝ) :
    (conditioned c s u).trace = (c * u 0)^2 + (s * u 1)^2 := by
  simp [conditioned, postAmplitude, Matrix.trace, Fin.sum_univ_two]
  ring

end QatlibQuantumEntanglement.Papers.OneSidedPure18
