module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imperfect-measurement witnesses and appendix corrections

ArXiv:2310.11946v2. The scalar disc bound, explicit separable evaluation and reported
experimental inequalities are proved independently of the numerical operator optimizations.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.MeasureGme24

/-- The radicand used by the two imperfect observables is normalized. -/
theorem imperfection_sq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 - 2 * ε) ^ 2 + (2 * Real.sqrt (ε * (1 - ε))) ^ 2 = 1 := by
  have hs : (Real.sqrt (ε * (1 - ε))) ^ 2 = ε * (1 - ε) :=
    Real.sq_sqrt (by nlinarith)
  nlinarith

/-- Scalar disc estimate behind the imperfect-Mermin correction. -/
theorem mermin_disc_bound {q s x y : ℝ}
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hqs : q ^ 2 + s ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 ≤ 1) :
    x ^ 2 + y ^ 2 + 4 * q * s * x * y ≤ (q + s) ^ 2 := by
  have hprod : 0 ≤ q * s := mul_nonneg hq hs
  nlinarith [mul_nonneg hprod (sq_nonneg (x - y)), sq_nonneg (x - y)]

/-- The scalar bound is attained on the diagonal of the normalized disc. -/
theorem mermin_disc_saturation {q s : ℝ}
    (hqs : q ^ 2 + s ^ 2 = 1) :
    (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 +
      4 * q * s * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (q + s) ^ 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [hs0]
  nlinarith [hqs]

/-- Product-state stabilizer evaluation at angle `pi/8`. -/
noncomputable def w3Product (q s : ℝ) : ℝ :=
  5 / (2 * Real.sqrt 2) * (q + s) ^ 3

/-- Printed Appendix C.6 expression. -/
noncomputable def printedC6 (ε : ℝ) : ℝ :=
  3 / 2 * (1 + Real.sqrt 2) - 3 * Real.sqrt 2 * ε - Real.sqrt 2 * (1 - 2 * ε) ^ 3 +
    2 * (3 + Real.sqrt 2 / 2 - 6 * ε + Real.sqrt 2 * (1 - 2 * ε) ^ 2) *
      Real.sqrt (ε * (1 - ε))

/-- The direct product-state value at zero imperfection. -/
theorem w3Product_zero : w3Product 1 0 = 5 * Real.sqrt 2 / 4 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold w3Product
  norm_num
  field_simp [hs]
  nlinarith

/-- Appendix C.6 reduces to `(3+sqrt(2))/2` at zero imperfection. -/
theorem printedC6_zero : printedC6 0 = (3 + Real.sqrt 2) / 2 := by
  simp [printedC6]
  ring

/-- The printed C.6 value contradicts the direct C.1--C.3 evaluation at zero error. -/
theorem printedC6_ne_direct : printedC6 0 ≠ w3Product 1 0 := by
  rw [printedC6_zero, w3Product_zero]
  intro h
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

/-- The missing epsilon in C.9 changes every nonzero error below one. -/
theorem c9_factor_correction {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (1 - 2 : ℝ) * ε < (1 - 2 * ε) * ε := by
  have hp : 0 < ε * (1 - ε) := mul_pos h0 (sub_pos.mpr h1)
  nlinarith

/-- Labels needed for the corrected perpendicular-observable choice. -/
inductive PauliLabel | X | Y | Z deriving DecidableEq

/-- Computational orthogonality table for the three Pauli directions. -/
def perpendicular : PauliLabel → PauliLabel → Bool
  | .X, .Y | .Y, .X | .X, .Z | .Z, .X | .Y, .Z | .Z, .Y => true
  | _, _ => false

/-- `Y` cannot be perpendicular to itself. -/
theorem y_not_perpendicular_self : perpendicular .Y .Y = false := rfl

/-- The corrected second choice `Yperp=X` is perpendicular. -/
theorem corrected_y_perpendicular_x : perpendicular .Y .X = true := rfl

/-- The ideal W-state witness has a nonzero detection gap. -/
theorem w_witness_gap : 1 + Real.sqrt 5 < 4 := by
  have hs : Real.sqrt 5 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

/-- The ideal cluster-state witness has a nonzero detection gap. -/
theorem cluster_witness_gap : (4 : ℝ) < 6 := by
  norm_num

/-- The reported alignment experiment exceeds the ideal four-qubit Mermin bound. -/
theorem false_positive_exceeds_ideal : (4 : ℝ) < 4178 / 1000 := by
  norm_num

/-- The reported Mermin and stabilizer values exceed their corrected bounds. -/
theorem corrected_experimental_violations :
    (438 / 100 : ℝ) < (74665 / 10000 : ℝ) ∧ (719 / 100 : ℝ) < (105168 / 10000 : ℝ) := by
  constructor <;> norm_num

/-- Both adapted GHZ-fidelity estimates are below their ideal-measurement estimates. -/
theorem adapted_fidelity_decreases :
    (8661 / 100 : ℝ) < (9325 / 100 : ℝ) ∧ (8807 / 100 : ℝ) < (9396 / 100 : ℝ) := by
  constructor <;> norm_num

/-- The reported adapted-Mermin visibility threshold improves the DI comparisons. -/
theorem visibility_threshold_comparison :
    (794 / 10 : ℝ) < (843 / 10 : ℝ) ∧ (843 / 10 : ℝ) < (864 / 10 : ℝ) := by
  constructor <;> norm_num

end QatlibQuantumEntanglement.Papers.MeasureGme24
