module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic CNOT recurrence families

ArXiv:2205.12091v3, Examples II.1–II.3 and Eqs. (16)–(30). Exact scalar
concurrence/success identities and reported comparisons are proved; SU(4) optimization,
full density-matrix maps and numerical optimality remain separate obligations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OptimalGates22

/-- The common denominator in the first rotated-Werner CNOT formulas. -/
noncomputable def cnotDen (x : ℝ) : ℝ := 5 - 4 * x + 8 * x ^ 2

/-- The denominator is strictly positive for every real parameter. -/
theorem cnotDen_pos (x : ℝ) : 0 < cnotDen x := by
  unfold cnotDen
  nlinarith [sq_nonneg (4 * x - 1)]

/-- At the pure endpoint the denominator is nine. -/
theorem cnotDen_one : cnotDen 1 = 9 := by norm_num [cnotDen]

/-- Output concurrence in Example II.1. -/
noncomputable def cnotConc11 (x : ℝ) : ℝ := 3 * (4 * x ^ 2 - 1) / cnotDen x

/-- Success probability in Example II.1. -/
noncomputable def cnotSuccess11 (x : ℝ) : ℝ := cnotDen x / 9

/-- The first CNOT map reaches unit concurrence at x=1. -/
theorem cnotConc11_one : cnotConc11 1 = 1 := by norm_num [cnotConc11, cnotDen]

/-- The first CNOT map gives zero concurrence at x=1/2. -/
theorem cnotConc11_half : cnotConc11 (1 / 2) = 0 := by norm_num [cnotConc11, cnotDen]

/-- The printed success probability is the common denominator over nine. -/
theorem cnotSuccess11_eq (x : ℝ) : cnotSuccess11 x = (5 - 4 * x + 8 * x ^ 2) / 9 := by
  rfl

/-- The first CNOT map succeeds with probability one at the pure endpoint. -/
theorem cnotSuccess11_one : cnotSuccess11 1 = 1 := by norm_num [cnotSuccess11, cnotDen]

/-- Example II.2 reaches a Bell state in one iteration. -/
noncomputable def perfectConc (_x : ℝ) : ℝ := 1

/-- Success probability for the one-step perfect family. -/
noncomputable def perfectSuccess (x : ℝ) : ℝ := x ^ 2 / 2

/-- The success probability of the perfect family is nonnegative. -/
theorem perfectSuccess_nonneg (x : ℝ) : 0 ≤ perfectSuccess x := by
  unfold perfectSuccess
  positivity

/-- The pure endpoint of Example II.2 succeeds with probability one half. -/
theorem perfectSuccess_one : perfectSuccess 1 = 1 / 2 := by norm_num [perfectSuccess]

/-- Output concurrence of the bare-CNOT family in Example II.3. -/
noncomputable def bareBellConc (x : ℝ) : ℝ := (1 - 2 * x) ^ 2

/-- Bare CNOT cannot improve Example II.3 on the unit interval. -/
theorem bareBellConc_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bareBellConc x ≤ |1 - 2 * x| := by
  have ha : |1 - 2 * x| ≤ 1 := by
    apply abs_le.2
    constructor <;> linarith
  unfold bareBellConc
  calc
    (1 - 2 * x) ^ 2 = |1 - 2 * x| ^ 2 := by rw [sq_abs]
    _ ≤ |1 - 2 * x| := by
      nlinarith [sq_nonneg (|1 - 2 * x| - 1), abs_nonneg (1 - 2 * x)]

/-- Direct finite recurrence evaluation for Eq. (16), with the zero-concurrence branch retained. -/
noncomputable def transformedConc (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0 else x * (2 * x - 1)

/-- The bare CNOT map cannot improve the input concurrence in Eq. (16). -/
theorem transformedConc_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    transformedConc x ≤ x := by
  unfold transformedConc
  by_cases hx : x ≤ 1 / 2
  · simp only [hx, reduceIte]
    linarith
  · have hm : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    simp only [hx, reduceIte]
    nlinarith

/-- Success probability shared by the transformed and two-parameter CNOT examples. -/
noncomputable def cnotSuccessXY (x : ℝ) : ℝ := (1 + x ^ 2) / 2

/-- Eq. (16) has the printed success probability. -/
theorem transformedSuccess_eq (x : ℝ) :
    cnotSuccessXY x = (1 + x ^ 2) / 2 := by rfl

/-- The success probability is one at x=1. -/
theorem transformedSuccess_one : cnotSuccessXY 1 = 1 := by norm_num [cnotSuccessXY]

/-- First-round concurrence in the two-parameter family, Eq. (18). -/
noncomputable def repeaterFirst (x : ℝ) : ℝ := 2 * |x| / (1 + x ^ 2)

/-- The first-round map improves |x| once |x|≤1. -/
theorem abs_le_repeaterFirst {x : ℝ} (habs : |x| ≤ 1) : |x| ≤ repeaterFirst x := by
  have hx1 : 0 ≤ 1 + |x| := by positivity
  have hm : 0 ≤ (1 - |x|) * (1 + |x|) :=
    mul_nonneg (sub_nonneg.mpr habs) hx1
  have hxa : |x| ^ 2 ≤ 1 := by nlinarith [hm]
  have hsxa : |x| ^ 2 = x ^ 2 := sq_abs x
  have hsq : x ^ 2 ≤ 1 := by nlinarith [hsxa, hxa]
  have hmul : |x| * x ^ 2 ≤ |x| * 1 :=
    mul_le_mul_of_nonneg_left hsq (abs_nonneg x)
  unfold repeaterFirst
  have hd : (0 : ℝ) < 1 + x ^ 2 := by positivity
  apply (le_div_iff₀ hd).2
  calc
    |x| * (1 + x ^ 2) = |x| + |x| * x ^ 2 := by ring
    _ ≤ |x| + |x| := by linarith [hmul]
    _ = 2 * |x| := by ring

/-- Second-round concurrence in the two-parameter family, Eq. (20). -/
noncomputable def repeaterSecond (x : ℝ) : ℝ :=
  4 * |x| * (1 + x ^ 2) / (1 + 6 * x ^ 2 + x ^ 4)

/-- The second-round concurrence is the iterated first-round map. -/
theorem repeaterSecond_iterate (x : ℝ) :
    repeaterSecond x = repeaterFirst (repeaterFirst x) := by
  have habs : |2 * |x| / (1 + x ^ 2)| = 2 * |x| / (1 + x ^ 2) := by
    apply abs_of_nonneg
    positivity
  unfold repeaterSecond repeaterFirst
  rw [habs]
  field_simp
  simp only [sq_abs]
  ring

/-- Second-round success probability in the two-parameter family, Eq. (21). -/
noncomputable def repeaterSecondSuccess (x : ℝ) : ℝ :=
  (1 + 6 * x ^ 2 + x ^ 4) / (2 * (1 + x ^ 2) ^ 2)

/-- Eq. (21) is the conditional second-round probability, not the two-round total. -/
theorem repeaterSecondSuccess_conditional (x : ℝ) :
    repeaterSecondSuccess x = cnotSuccessXY (repeaterFirst x) := by
  unfold repeaterSecondSuccess cnotSuccessXY repeaterFirst
  field_simp
  simp only [sq_abs]
  ring

/-- The total two-round success probability multiplies both conditional probabilities. -/
noncomputable def repeaterOverallSuccess (x : ℝ) : ℝ :=
  cnotSuccessXY x * repeaterSecondSuccess x

/-- The total probability expands to the product of the two one-round formulas. -/
theorem repeaterOverallSuccess_eq_product (x : ℝ) :
    repeaterOverallSuccess x = cnotSuccessXY x * cnotSuccessXY (repeaterFirst x) := by
  unfold repeaterOverallSuccess
  rw [repeaterSecondSuccess_conditional]

/-- The two Bell weights obtained by the state-dependent local preparation. -/
noncomputable def localPreparedWeights (r : ℝ) : ℝ × ℝ :=
  ((1 + r) / 2, (1 - r) / 2)

/-- The local-preparation weights normalize for every r. -/
theorem localPreparedWeights_normalized (r : ℝ) :
    (localPreparedWeights r).1 + (localPreparedWeights r).2 = 1 := by
  unfold localPreparedWeights
  ring

/-- Concurrence after the state-dependent local preparation and CNOT, Eq. (28). -/
noncomputable def localImprovedConc (x y : ℝ) : ℝ :=
  2 * Real.sqrt (x ^ 2 + y ^ 2) / (1 + x ^ 2 + y ^ 2)

/-- The state-dependent protocol improves, rather than impairs, the input concurrence. -/
theorem localImprovedConc_ge {x y : ℝ} (hr : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ localImprovedConc x y := by
  have hr0 : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
  have hm : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) * (1 - Real.sqrt (x ^ 2 + y ^ 2)) :=
    mul_nonneg hr0 (sub_nonneg.mpr hr)
  have hsum : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hr2 : (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hsum
  unfold localImprovedConc
  have hd : (0 : ℝ) < 1 + x ^ 2 + y ^ 2 := by positivity
  apply (le_div_iff₀ hd).2
  nlinarith [hm, hr2]

/-- At the product endpoint the state-dependent output concurrence is zero. -/
theorem localImprovedConc_zero : localImprovedConc 0 0 = 0 := by
  norm_num [localImprovedConc]

/-- At the pure endpoint the state-dependent output concurrence is one. -/
theorem localImprovedConc_one : localImprovedConc 1 0 = 1 := by
  norm_num [localImprovedConc]

/-- Table I reports a slight general-SU(4) advantage after the first recurrence round. -/
theorem reportedGeneral_advantage_one : (0.751 : ℝ) < 0.753 := by norm_num

/-- Table I reports a general-SU(4) advantage after the second recurrence round. -/
theorem reportedGeneral_advantage_two : (0.798 : ℝ) < 0.897 := by norm_num

/-- Table I reports a general-SU(4) advantage after the third recurrence round. -/
theorem reportedGeneral_advantage_three : (0.937 : ℝ) < 0.968 := by norm_num

/-- The first example's reported CNOT cost is below the input average cost 1/2. -/
theorem reportedRotatedCost : (0.450103 : ℝ) < 1 / 2 := by norm_num

end QatlibQuantumEntanglement.Papers.OptimalGates22
