module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# X-state normalization and finite purification examples

ArXiv:1608.08585v1, Eqs. (10)–(22) and (29)–(33).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GeneralPur16

/-- The X-state normalization N after two bilateral projections. -/
def normalization (r1 r2 r3 r4 : ℝ) : ℝ := (r1 + r2) ^ 2 + (r3 + r4) ^ 2

/-- Four output diagonal coefficients in the X-state map. -/
noncomputable def outputDiagonal (r1 r2 r3 r4 : ℝ) : Fin 4 → ℝ
  | 0 => (r1 ^ 2 + r2 ^ 2) / normalization r1 r2 r3 r4
  | 1 => 2 * r3 * r4 / normalization r1 r2 r3 r4
  | 2 => 2 * r1 * r2 / normalization r1 r2 r3 r4
  | 3 => (r3 ^ 2 + r4 ^ 2) / normalization r1 r2 r3 r4

/-- Unit input trace rewrites N in the two-variable form of Eq. (16). -/
theorem normalization_eq_two_variable {r1 r2 r3 r4 : ℝ}
    (h : r1 + r2 + r3 + r4 = 1) :
    normalization r1 r2 r3 r4 = (r1 + r2) ^ 2 + (1 - r1 - r2) ^ 2 := by
  unfold normalization
  nlinarith

/-- N is at least one half for a normalized nonnegative diagonal. -/
theorem normalization_ge_half {r1 r2 r3 r4 : ℝ}
    (h : r1 + r2 + r3 + r4 = 1) (h34 : 0 ≤ r3 + r4) :
    1 / 2 ≤ normalization r1 r2 r3 r4 := by
  have hx : r1 + r2 ≤ 1 := by linarith
  rw [normalization_eq_two_variable h]
  nlinarith [sq_nonneg ((r1 + r2) - 1 / 2)]

/-- The four output diagonal entries are normalized whenever N is nonzero. -/
theorem outputDiagonal_sum {r1 r2 r3 r4 : ℝ} (hN : normalization r1 r2 r3 r4 ≠ 0) :
    (∑ i, outputDiagonal r1 r2 r3 r4 i) = 1 := by
  simp [Fin.sum_univ_four, outputDiagonal]
  field_simp [hN]
  unfold normalization
  ring

/-- The first output diagonal dominates the third, as required by Eq. (15). -/
theorem output_zero_ge_two {r1 r2 r3 r4 : ℝ} (hN : 0 < normalization r1 r2 r3 r4) :
    outputDiagonal r1 r2 r3 r4 2 ≤ outputDiagonal r1 r2 r3 r4 0 := by
  have hdiff : outputDiagonal r1 r2 r3 r4 0 - outputDiagonal r1 r2 r3 r4 2 =
      (r1 - r2) ^ 2 / normalization r1 r2 r3 r4 := by
    simp [outputDiagonal]
    field_simp [ne_of_gt hN]
    ring_nf
  have hs : 0 ≤ outputDiagonal r1 r2 r3 r4 0 - outputDiagonal r1 r2 r3 r4 2 := by
    rw [hdiff]
    positivity
  linarith

/-- The fourth output diagonal dominates the second. -/
theorem output_three_ge_one {r1 r2 r3 r4 : ℝ} (hN : 0 < normalization r1 r2 r3 r4) :
    outputDiagonal r1 r2 r3 r4 1 ≤ outputDiagonal r1 r2 r3 r4 3 := by
  have hdiff : outputDiagonal r1 r2 r3 r4 3 - outputDiagonal r1 r2 r3 r4 1 =
      (r3 - r4) ^ 2 / normalization r1 r2 r3 r4 := by
    simp [outputDiagonal]
    field_simp [ne_of_gt hN]
    ring_nf
  have hs : 0 ≤ outputDiagonal r1 r2 r3 r4 3 - outputDiagonal r1 r2 r3 r4 1 := by
    rw [hdiff]
    positivity
  linarith

/-- Example 1's one-step fidelity. -/
noncomputable def example1Fidelity (x : ℝ) : ℝ := x ^ 2 / (x ^ 2 + (1 - x) ^ 2)

/-- Example 1 strictly improves fidelity on the stated interval. -/
theorem example1_improves {x : ℝ} (hx : 1 / 2 < x) (hx1 : x < 1) :
    x < example1Fidelity x := by
  have hden : 0 < x ^ 2 + (1 - x) ^ 2 := by positivity
  unfold example1Fidelity
  rw [lt_div_iff₀ hden]
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx1)]

/-- The denominator in Example 2 before simplification. -/
def example2Denominator (c : ℝ) : ℝ := 2 * c ^ 2 + (1 - 2 * c) - (1 - c) ^ 2

/-- Example 2's denominator is exactly c². -/
theorem example2Denominator_eq (c : ℝ) : example2Denominator c = c ^ 2 := by
  unfold example2Denominator
  ring

/-- Example 2 reaches unit fidelity in one step for nonzero c. -/
theorem example2_perfect {c : ℝ} (hc : c ≠ 0) :
    c ^ 2 / example2Denominator c = 1 := by
  rw [example2Denominator_eq]
  field_simp [hc]

/-- Example 2's success probability is c²/2. -/
theorem example2_success (c : ℝ) : example2Denominator c / 2 = c ^ 2 / 2 := by
  rw [example2Denominator_eq]

/-- The parametrized family has no overlap above one half in the stated normalization. -/
theorem example2_overlap_le {c y : ℝ} (hc : c ≤ 1 / 2) (hy : y ≤ 1 / 2) :
    c * (1 - y) + (1 - c) * y ≤ 1 / 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hy)]

end QatlibQuantumEntanglement.Papers.GeneralPur16
