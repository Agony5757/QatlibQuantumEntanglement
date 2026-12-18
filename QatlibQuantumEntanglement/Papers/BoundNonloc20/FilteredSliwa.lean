module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Printed bound-entangled state and filtering arithmetic

ArXiv:1904.07899v1, Eqs. (14)–(16). These declarations check the supplied
scalar coefficients; the POVM local model and Bell-expectation derivation stay explicit review obligations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundNonloc20

/-- The eight diagonal coefficients in Eq. (14). -/
def printedDiagonal : List ℝ := [0.0290, 0.0412, 0.0412, 0.1352, 0.0412, 0.1352, 0.1352, 0.4418]

theorem printedDiagonal_sum : printedDiagonal.sum = 1 := by
  norm_num [printedDiagonal]

/-- The reported Śliwa expectation exceeds its local bound. -/
def printedSliwa : ℝ := 3.0152

theorem printedSliwa_violates : 3 < printedSliwa := by
  norm_num [printedSliwa]

/-- The determinant of a two-by-two matrix, used for the printed filters. -/
def det2 (a b c d : ℝ) : ℝ := a * d - b * c

theorem filterA_invertible :
    det2 0.4310 (-0.2971) (-0.2488) 0.7291 ≠ 0 := by
  norm_num [det2]

theorem filterB_invertible :
    det2 0.0342 (-0.0808) (-0.3664) 0.8688 ≠ 0 := by
  norm_num [det2]

theorem filterC_invertible :
    det2 0.3268 (-0.1873) (-0.1773) 0.6440 ≠ 0 := by
  norm_num [det2]

/-- Squared lengths of the two printed observable directions. -/
def observableOneNormSq : ℝ := 0.7909 ^ 2 + 0.6119 ^ 2

def observableTwoNormSq : ℝ := 0.2344 ^ 2 + 0.9721 ^ 2

theorem observable_directions_nonzero : 0 < observableOneNormSq ∧ 0 < observableTwoNormSq := by
  constructor <;> norm_num [observableOneNormSq, observableTwoNormSq]

/-- The approximate numerical normalization is checked to four decimal places. -/
theorem observable_directions_near_unit :
    |observableOneNormSq - 1| < 0.001 ∧ |observableTwoNormSq - 1| < 0.001 := by
  constructor <;> norm_num [observableOneNormSq, observableTwoNormSq, abs_lt]

end QatlibQuantumEntanglement.Papers.BoundNonloc20
