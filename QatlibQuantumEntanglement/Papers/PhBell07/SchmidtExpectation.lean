module

public import QatlibQuantumEntanglement.Papers.PhBell07.QuadraticCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Schmidt-projector expectations in the Peres–Horodecki criterion

Chen and Hu, arXiv:0705.2271v2, Eqs. (5)–(9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PhBell07

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones

/-- Computational basis for two qubits. -/
abbrev TwoQubit := Fin 2 × Fin 2

/-- The Schmidt amplitudes in Eq. (5), with arbitrary real coefficients. -/
def schmidtKet (s c : ℝ) (i : TwoQubit) : ℂ :=
  if i = (0, 0) then (s : ℂ) else if i = (1, 1) then (c : ℂ) else 0

/-- The first, second and third expectation coefficients in Eq. (8)
after partial transpose, in the computational local bases. -/
def yOne (ρ : Matrix TwoQubit TwoQubit ℂ) : ℝ :=
  2 * ((ρ (0, 1) (1, 0)).re + (ρ (1, 0) (0, 1)).re)

def yTwo (ρ : Matrix TwoQubit TwoQubit ℂ) : ℝ :=
  2 * ((ρ (0, 0) (0, 0)).re - (ρ (1, 1) (1, 1)).re)

def yThree (ρ : Matrix TwoQubit TwoQubit ℂ) : ℝ :=
  2 * ((ρ (0, 0) (0, 0)).re + (ρ (1, 1) (1, 1)).re)

/-- The partially transposed Schmidt projector has the polynomial
expectation used to derive Eq. (4). -/
theorem schmidtExpectation_quadratic (ρ : Matrix TwoQubit TwoQubit ℂ) (t : ℝ) :
    4 * (ρ * partialTransposeRef (pureState (schmidtKet t 1))).trace.re =
      (yTwo ρ + yThree ρ) * t ^ 2 + 2 * yOne ρ * t + (yThree ρ - yTwo ρ) := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTransposeRef_apply, pureState, Matrix.vecMulVec_apply, schmidtKet, yOne, yTwo, yThree,
    Complex.mul_re, Complex.ofReal_re, Complex.add_re]
  ring

/-- Nonnegativity on the real Schmidt chart is equivalent to the two
diagonal bounds and the quadratic condition in these local bases. -/
theorem schmidtExpectation_nonneg_iff (ρ : Matrix TwoQubit TwoQubit ℂ) :
    (∀ t : ℝ, 0 ≤ (ρ * partialTransposeRef (pureState (schmidtKet t 1))).trace.re) ↔
      0 ≤ yTwo ρ + yThree ρ ∧ 0 ≤ yThree ρ - yTwo ρ ∧
        (yOne ρ) ^ 2 + (yTwo ρ) ^ 2 ≤ (yThree ρ) ^ 2 := by
  rw [← coefficient_quadratic_nonneg_iff]
  constructor <;> intro h t <;> linarith [h t, schmidtExpectation_quadratic ρ t]

end QatlibQuantumEntanglement.Papers.PhBell07
