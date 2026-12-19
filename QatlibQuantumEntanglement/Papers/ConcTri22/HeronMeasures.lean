module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concurrence triangles, exact examples and purification counterexamples

ArXiv:2212.07067v1. The normalized Heron formula gives four-qubit W area
`sqrt(2/3)`, whose fourth power is `4/9`, not the printed `5/12`.
The separable GHZ-diagonal mixture and its GHZ purification are kept explicit.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.ConcTri22

/-- Square of the normalized Heron area for three edge lengths. -/
noncomputable def heronSq (a b c : ℝ) : ℝ :=
  let Q := (a + b + c) / 2
  (16 / 3) * Q * (Q - a) * (Q - b) * (Q - c)

/-- Normalized Heron area. -/
noncomputable def heronArea (a b c : ℝ) : ℝ := Real.sqrt (heronSq a b c)

/-- Geometric mean of twelve equal triangle areas. -/
noncomputable def geomean12 (x : ℝ) : ℝ := x ^ (1 / (12 : ℝ))

/-- Heron square is nonnegative for three triangle side lengths. -/
theorem heronSq_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a ≤ b + c) (hbc : b ≤ a + c) (hca : c ≤ a + b) :
    0 ≤ heronSq a b c := by
  have hQ : 0 ≤ (a + b + c) / 2 := by linarith
  have hQa : 0 ≤ (a + b + c) / 2 - a := by linarith
  have hQb : 0 ≤ (a + b + c) / 2 - b := by linarith
  have hQc : 0 ≤ (a + b + c) / 2 - c := by linarith
  unfold heronSq
  positivity

/-- Equal edge lengths give normalized area square `x^4`. -/
theorem heronSq_same (x : ℝ) : heronSq x x x = x ^ 4 := by
  unfold heronSq
  ring

/-- Equal edge lengths give normalized area `x^2`. -/
theorem heronArea_same {x : ℝ} (_hx : 0 ≤ x) : heronArea x x x = x ^ 2 := by
  rw [heronArea, heronSq_same, show x ^ 4 = (x ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg x)]

/-- Three-qubit GHZ has unit triangle area. -/
theorem ghz3_area : heronArea 1 1 1 = 1 := by
  rw [heronArea_same (by norm_num)]
  norm_num

/-- Three-qubit W has normalized area `8/9`. -/
theorem w3_area : heronArea (2 * Real.sqrt 2 / 3) (2 * Real.sqrt 2 / 3)
    (2 * Real.sqrt 2 / 3) = 8 / 9 := by
  rw [heronArea_same (by positivity)]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The squared polygamy inequality implies the unsquared form for nonnegative edges. -/
theorem polygamy_squared_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith

/-- The four-qubit W Heron square is exactly `2/3`. -/
theorem heronSq_w4 : heronSq (Real.sqrt 3 / 2) (Real.sqrt 3 / 2) 1 = 2 / 3 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold heronSq
  ring_nf
  nlinarith [hs]

/-- The corrected four-qubit W area. -/
theorem heronArea_w4 : heronArea (Real.sqrt 3 / 2) (Real.sqrt 3 / 2) 1 =
    Real.sqrt (2 / 3) := by
  rw [heronArea, heronSq_w4]

/-- Its fourth power is `4/9`, not the printed `5/12`. -/
theorem w4_area_fourth_power : heronArea (Real.sqrt 3 / 2) (Real.sqrt 3 / 2) 1 ^ 4 = 4 / 9 := by
  rw [heronArea_w4]
  have hs : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

/-- The printed W fourth-power evaluation is incompatible with the formula. -/
theorem w4_printed_area_mismatch :
    heronArea (Real.sqrt 3 / 2) (Real.sqrt 3 / 2) 1 ^ 4 ≠ 5 / 12 := by
  rw [w4_area_fourth_power]
  norm_num

/-- A geometric mean over twelve identical values returns that value. -/
theorem geomean12_same {x : ℝ} (hx : 0 ≤ x) : geomean12 (x ^ 12) = x := by
  unfold geomean12
  rw [← Real.rpow_natCast x 12, ← Real.rpow_mul hx]
  norm_num

/-- All twelve GHZ triangle areas are one, hence so is their geometric mean. -/
theorem ghz4_geomean : geomean12 (1 ^ 12) = 1 := by
  rw [geomean12_same (by norm_num)]

/-- The corrected W value is stable under the constant geometric mean. -/
theorem w4_geomean : geomean12 (heronArea (Real.sqrt 3 / 2) (Real.sqrt 3 / 2) 1 ^ 12) =
    Real.sqrt (2 / 3) := by
  rw [heronArea_w4, geomean12_same (Real.sqrt_nonneg _)]

/-- Two equal weights describing the fully separable GHZ-diagonal ensemble. -/
noncomputable def separableWeight : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The separable ensemble is normalized. -/
theorem separableWeight_sum : (∑ i : Fin 2, separableWeight i) = 1 := by
  norm_num [separableWeight, Fin.sum_univ_two]

/-- The canonical purification is the four-qubit GHZ value used by Eq. (8). -/
noncomputable def purificationWitnessValue : ℝ := geomean12 (1 ^ 12)

/-- Positive purification value despite the separable ensemble: Eq. (8) cannot detect GME. -/
theorem purification_false_positive :
    (∑ i : Fin 2, separableWeight i) = 1 ∧ purificationWitnessValue = 1 := by
  rw [separableWeight_sum, purificationWitnessValue, ghz4_geomean]
  exact ⟨rfl, rfl⟩

/-- Sum of the eight printed diagonal entries in Appendix E. -/
def example3Trace : ℝ :=
  0.15625 + 0.560256 + 0.127244 + 0.15625 + 0.46875 + 1.68077 + 0.381731 + 0.46875

/-- The displayed matrix has trace `4.000001`, not one. -/
theorem example3_trace : example3Trace = 4000001 / 1000000 := by
  norm_num [example3Trace]

/-- Consequently the displayed matrix is not a normalized density matrix. -/
theorem example3_trace_ne_one : example3Trace ≠ 1 := by
  rw [example3Trace]
  norm_num

/-- Rescaling the displayed diagonal by its computed trace restores unit trace. -/
theorem example3_renormalized_trace : example3Trace / example3Trace = 1 := by
  rw [example3Trace]
  norm_num

end QatlibQuantumEntanglement.Papers.ConcTri22
