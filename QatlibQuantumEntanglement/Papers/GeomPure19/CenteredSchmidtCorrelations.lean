module

public import QatlibQuantumEntanglement.Papers.ExpTilt18.IdealTiltedScore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite centered correlations of a real two-qubit Schmidt state

ArXiv:1910.04989v3, Eq. (2) and the measurement plane of the qubit reference.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GeomPure19

open Matrix
open scoped Kronecker
open QatlibQuantumEntanglement.Papers.ExpTilt18

abbrev Pair := Fin 2 × Fin 2

/-- A planar observable with two independent Cartesian coordinates. -/
noncomputable def direction (z x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := z • Z + x • X

/-- Evaluation of an actual finite matrix in the rank-one Schmidt target. -/
noncomputable def expected (a b : ℝ) (M : Matrix Pair Pair ℝ) : ℝ :=
  (Matrix.vecMulVec (target a b) (target a b) * M).trace

/-- The two marginal expectations and the joint expectation in the planar
Schmidt model. -/
theorem planar_correlations (a b z x w y : ℝ) :
    expected a b (direction z x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        z * (a^2-b^2) ∧
    expected a b ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ direction w y) =
        w * (a^2-b^2) ∧
    expected a b (direction z x ⊗ₖ direction w y) =
        z*w*(a^2+b^2) + 2*a*b*x*y := by
  simp [expected, direction, target, Z, X, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
  constructor
  · ring
  · constructor <;> ring

/-- Subtracting the marginal product makes the diagonal correlation
coefficient equal to the squared Schmidt coherence. -/
theorem centered_correlation (a b z x w y : ℝ) (h : a^2+b^2=1) :
    expected a b (direction z x ⊗ₖ direction w y) -
      expected a b (direction z x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        expected a b ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ direction w y) =
      (2*a*b)^2*z*w + 2*a*b*x*y := by
  obtain ⟨hA,hB,hAB⟩ := planar_correlations a b z x w y
  rw [hA,hB,hAB,h,mul_one]
  have hrel : (a^2-b^2)^2 + (2*a*b)^2 = 1 := by
    linear_combination (a^2+b^2+1)*h
  linear_combination -z*w*hrel

end QatlibQuantumEntanglement.Papers.GeomPure19
