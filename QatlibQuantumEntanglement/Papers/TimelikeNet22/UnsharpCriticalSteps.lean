module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical unsharpness recursion for sequential bi-nonlocality

ArXiv:2203.05353v1, §III B Eqs. (26)–(27) (Proposition I, unidirectional sharing starting from
`G'₁ᶜʳ = 1/2`) and §III C Eqs. (30)–(31) (Proposition II, equal-precision bidirectional sharing
starting from `G₁ᶜʳ = 1/√2`).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TimelikeNet22

/-- Critical-precision recursion `G_{i+1} = 2 G_i / (1 + √(1 - G_i²))` of Eqs. (27) and (31). -/
noncomputable def nextG (G : ℝ) : ℝ := 2 * G / (1 + Real.sqrt (1 - G ^ 2))

/-- Rational bounds `7/5 < √2 ≤ 3/2`. -/
theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_le_iff]; norm_num

/-- Rational lower bound `8/5 < √3`. -/
theorem sqrt_three_bounds : 8 / 5 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Proposition II, Eqs. (30)–(31): starting from `G₁ᶜʳ = 1 / √2`, the first recursion step gives
`G₂ᶜʳ = 2 (√2 - 1) ≈ 0.828`. -/
theorem nextG_inv_sqrt_two : nextG (1 / Real.sqrt 2) = 2 * (Real.sqrt 2 - 1) := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hd : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold nextG
  rw [hsq, hhalf, hd]
  have hne : (1 : ℝ) + 1 / Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Proposition I, Eqs. (26)–(27): starting from `G'₁ᶜʳ = 1 / 2`, the first recursion step gives
`G'₂ᶜʳ = 2 (2 - √3) ≈ 0.536`. -/
theorem nextG_one_half : nextG (1 / 2) = 2 * (2 - Real.sqrt 3) := by
  have hsq : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  have hd : Real.sqrt (1 - (1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show (1 - (1 / 4 : ℝ)) = (3 : ℝ) / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold nextG
  rw [hsq, hd]
  have hne : (1 : ℝ) + Real.sqrt 3 / 2 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Proposition I numerical check: `2 (2 - √3)` matches the printed `G'₂ᶜʳ = 0.536` within `10⁻³`. -/
theorem unidirectional_second_value_approx : |2 * (2 - Real.sqrt 3) - 0.536| < 1 / 1000 := by
  have hl : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hu : Real.sqrt 3 < (1.7322 : ℝ) := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  rw [abs_lt]; constructor <;> linarith

/-- The bidirectional second step `2 (√2 - 1)` exceeds the threshold `4 / 5`. -/
theorem four_fifth_lt_inv_sqrt_two_step : 4 / 5 < 2 * (Real.sqrt 2 - 1) := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  linarith

/-- The unidirectional second step `2 (2 - √3)` stays below the threshold `4 / 5`. -/
theorem one_half_step_lt_four_fifth : 2 * (2 - Real.sqrt 3) < 4 / 5 := by
  have h := sqrt_three_bounds
  linarith

/-- The bidirectional second step `2 (√2 - 1)` still lies inside the physical range `≤ 1`. -/
theorem two_step_le_one : 2 * (Real.sqrt 2 - 1) ≤ 1 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  linarith

/-- A recursion step leaves the physical range `G ≤ 1` exactly when the previous
value exceeds `4 / 5`. -/
theorem nextG_gt_one_iff (G : ℝ) (h0 : 0 ≤ G) (h1 : G ≤ 1) :
    1 < nextG G ↔ 4 / 5 < G := by
  have hs0 : 0 ≤ 1 - G ^ 2 := by nlinarith
  have hspos : 0 < 1 + Real.sqrt (1 - G ^ 2) := by positivity
  unfold nextG
  rw [lt_div_iff₀ hspos]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hle : Real.sqrt (1 - G ^ 2) ≥ 2 * G - 1 := by
      by_cases hneg : 2 * G - 1 < 0
      · exact le_trans (by linarith) (Real.sqrt_nonneg _)
      rw [ge_iff_le, Real.le_sqrt (by linarith) hs0]
      have hm : G * (5 * G - 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
      nlinarith
    linarith
  · intro h
    have hlt : 2 * G - 1 > Real.sqrt (1 - G ^ 2) := by
      rw [gt_iff_lt, Real.sqrt_lt (by nlinarith) (by linarith)]
      have hm : 0 < G * (5 * G - 4) := mul_pos (by linarith) (by linarith)
      nlinarith
    linarith

/-- Proposition II: starting from `G₁ᶜʳ = 1 / √2`, the second step `G₂ᶜʳ = 2 (√2 - 1)` exceeds
`4 / 5`, so the third critical precision `G₃ᶜʳ` exceeds `1`, capping equal-precision bidirectional
sharing at two observers per side. -/
theorem bidirectional_third_exceeds_one :
    1 < nextG (nextG (1 / Real.sqrt 2)) := by
  rw [nextG_inv_sqrt_two,
    nextG_gt_one_iff _ (by linarith [four_fifth_lt_inv_sqrt_two_step]) two_step_le_one]
  exact four_fifth_lt_inv_sqrt_two_step

/-- Combined summary of the critical precision steps in Propositions I and II:
unidirectional sharing from `1 / 2` yields `2 (2 - √3) ≈ 0.536 < 4 / 5`, while equal-precision
bidirectional sharing from `1 / √2` yields `2 (√2 - 1) > 4 / 5` and exits `≤ 1` at the third
observer. -/
theorem unidirectional_and_bidirectional_critical_steps :
    nextG (1 / 2) = 2 * (2 - Real.sqrt 3) ∧
      |2 * (2 - Real.sqrt 3) - 0.536| < 1 / 1000 ∧
      2 * (2 - Real.sqrt 3) < 4 / 5 ∧
      nextG (1 / Real.sqrt 2) = 2 * (Real.sqrt 2 - 1) ∧
      4 / 5 < 2 * (Real.sqrt 2 - 1) ∧
      1 < nextG (nextG (1 / Real.sqrt 2)) :=
  ⟨nextG_one_half, unidirectional_second_value_approx, one_half_step_lt_four_fifth,
    nextG_inv_sqrt_two, four_fifth_lt_inv_sqrt_two_step, bidirectional_third_exceeds_one⟩

end QatlibQuantumEntanglement.Papers.TimelikeNet22
