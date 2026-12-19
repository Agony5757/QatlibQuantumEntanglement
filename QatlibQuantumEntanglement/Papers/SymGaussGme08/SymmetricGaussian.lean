module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Gaussian states: finite covariance identities and GLEMS branch findings

ArXiv:0805.2942v2, Eqs. (10)–(15). At `N=2` the printed plus sign in `z₂` gives the symplectic
value `b−√(b²−1)<1` for `b>1`; the minus sign gives determinant one. The reduced determinant
(11) is rewritten as `1+2L(N−L)(cosh4r−1)/N²` and its concavity is checked. For GLEMS (13), the
squared-variable formulation gives an exact discontinuity at `a²=7/4,b²=5/4,c₁²=13/8`: the first
branch tends to `16/25`, while the middle branch is continuous there with value `35/32`. At `c=1`
the first branch also has zero denominator whenever `a²≠b²`. The symplectic diagonalization for
general `N`, the full optimization and asymptotic molecular claims remain open.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.SymGaussGme08

/-- Smallest symplectic value of the two-mode covariance matrix with the printed `z₂` sign. -/
noncomputable def printedNuMin (b : ℝ) : ℝ := b - Real.sqrt (b ^ 2 - 1)

theorem printedNuMin_lt_one {b : ℝ} (hb : 1 < b) : printedNuMin b < 1 := by
  unfold printedNuMin
  have hs : b - 1 < Real.sqrt (b ^ 2 - 1) := by
    apply (Real.lt_sqrt (by linarith)).2
    nlinarith
  linarith

theorem printedNuMin_pos {b : ℝ} (hb : 1 < b) : 0 < printedNuMin b := by
  unfold printedNuMin
  have hs : Real.sqrt (b ^ 2 - 1) < b := by
    apply (Real.sqrt_lt (by nlinarith) (by linarith)).2
    nlinarith
  linarith

/-- The two printed-sign symplectic values multiply to one, so the smaller one is below one. -/
theorem printedNuMin_mul_nuMax {b : ℝ} (hb : 1 < b) :
    printedNuMin b * (b + Real.sqrt (b ^ 2 - 1)) = 1 := by
  unfold printedNuMin
  have hs : (Real.sqrt (b ^ 2 - 1)) ^ 2 = b ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  nlinarith

/-- Determinant of the two-mode fully symmetric covariance matrix with the corrected minus sign. -/
theorem correctedN2_determinant {b z : ℝ} (hz : z ^ 2 = b ^ 2 - 1) :
    (b ^ 2 - z ^ 2) * (b ^ 2 - (-z) ^ 2) = 1 := by
  rw [neg_sq, hz]
  ring

/-- Parameter `b²` in the pure-state parameterization (10). -/
noncomputable def bSquared (n c : ℝ) : ℝ :=
  ((n - 2) * n + 2 * (n - 1) * c + 2) / n ^ 2

theorem bSquared_two (c : ℝ) : bSquared 2 c = (c + 1) / 2 := by
  unfold bSquared
  norm_num
  ring

/-- Determinant (11) of the reduced `L`-mode covariance matrix, with `c=cosh(4r)`. -/
noncomputable def reducedDeterminant (n l c : ℝ) : ℝ :=
  (2 * l ^ 2 - 2 * n * l + 2 * (n - l) * l * c + n ^ 2) / n ^ 2

/-- The determinant is `1+2L(N−L)(c−1)/N²`. -/
theorem reducedDeterminant_simplified (n l c : ℝ) (hn : n ≠ 0) :
    reducedDeterminant n l c = 1 + 2 * l * (n - l) * (c - 1) / n ^ 2 := by
  unfold reducedDeterminant
  field_simp
  ring

/-- Concavity in `L`: the centered three-point second difference is `4(1−c)/N²`. -/
theorem reducedDeterminant_secondDifference (n l c : ℝ) (hn : n ≠ 0) :
    reducedDeterminant n (l + 1) c - 2 * reducedDeterminant n l c +
      reducedDeterminant n (l - 1) c = 4 * (1 - c) / n ^ 2 := by
  unfold reducedDeterminant
  field_simp
  ring

theorem reducedDeterminant_concave {n l c : ℝ} (hn : n ≠ 0) (hc : 1 ≤ c) :
    reducedDeterminant n (l + 1) c + reducedDeterminant n (l - 1) c ≤
      2 * reducedDeterminant n l c := by
  have h := reducedDeterminant_secondDifference n l c hn
  have hn2 : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  have hnonpos : 4 * (1 - c) / n ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hn2.le
  linarith

/-- First branch of the GLEMS function in squared variables `A=a²,B=b²,C=c²`. -/
noncomputable def glemsFirstSq (a b c : ℝ) : ℝ := (a - b) ^ 2 / (c - 1) ^ 2

/-- The squared branch point `c₂²=a²+b²−1`. -/
noncomputable def glemsC2Sq (a b : ℝ) : ℝ := a + b - 1

/-- The squared branch point `c₁²` printed below (13). -/
noncomputable def glemsC1Sq (a b : ℝ) : ℝ :=
  ((a - b) ^ 2 + 2 * (a + b) +
    Real.sqrt ((a - b) ^ 2 + 8 * (a + b) * |a - b|)) / (2 * (a + b))

/-- The eight-factor discriminant of (13), expanded in the squared variables. -/
noncomputable def glemsDeltaSq (a b c : ℝ) : ℝ :=
  1 - 4 * c - 4 * b - 4 * a + 6 * c ^ 2 + 4 * b * c + 6 * b ^ 2 + 4 * a * c +
    4 * a * b + 6 * a ^ 2 - 4 * c ^ 3 + 4 * b * c ^ 2 + 4 * b ^ 2 * c - 4 * b ^ 3 +
    4 * a * c ^ 2 - 40 * a * b * c + 4 * a * b ^ 2 + 4 * a ^ 2 * c + 4 * a ^ 2 * b -
    4 * a ^ 3 + c ^ 4 - 4 * b * c ^ 3 + 6 * b ^ 2 * c ^ 2 - 4 * b ^ 3 * c + b ^ 4 -
    4 * a * c ^ 3 + 4 * a * b * c ^ 2 + 4 * a * b ^ 2 * c - 4 * a * b ^ 3 +
    6 * a ^ 2 * c ^ 2 + 4 * a ^ 2 * b * c + 6 * a ^ 2 * b ^ 2 - 4 * a ^ 3 * c -
    4 * a ^ 3 * b + a ^ 4

/-- The expanded discriminant is exactly the product printed in the second branch of (13). -/
theorem glemsDeltaSq_eq_product (a b c : ℝ) :
    glemsDeltaSq (a ^ 2) (b ^ 2) (c ^ 2) =
      (a - b - c - 1) * (a - b - c + 1) * (a + b - c - 1) * (a + b - c + 1) *
      (a - b + c - 1) * (a - b + c + 1) * (a + b + c - 1) * (a + b + c + 1) := by
  unfold glemsDeltaSq
  ring

/-- Middle branch of GLEMS (13), using squared variables. -/
noncomputable def glemsMiddleSq (a b c : ℝ) : ℝ :=
  (2 * (a + b) * (c + 1) + 2 * a * b - a ^ 2 - b ^ 2 - (c - 1) ^ 2 -
    Real.sqrt (glemsDeltaSq a b c)) / (8 * c)

/-- Piecewise GLEMS function in squared variables; the physical square roots are handled separately. -/
noncomputable def glemsDSq (a b c : ℝ) : ℝ :=
  if c < glemsC1Sq a b then glemsFirstSq a b c
    else if c < glemsC2Sq a b then glemsMiddleSq a b c else 1

/-- Exact branch-point evaluation for the counterexample `a²=7/4,b²=5/4`. -/
theorem counterexample_c1Sq : glemsC1Sq (7 / 4) (5 / 4) = 13 / 8 := by
  unfold glemsC1Sq
  norm_num [abs_of_nonneg]
  rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem counterexample_c2Sq : glemsC2Sq (7 / 4) (5 / 4) = 2 := by
  unfold glemsC2Sq
  norm_num

/-- Left branch value at the printed `c₁`. -/
theorem counterexample_leftValue : glemsFirstSq (7 / 4) (5 / 4) (13 / 8) = 16 / 25 := by
  unfold glemsFirstSq
  norm_num

/-- The discriminant is `(57/64)²` at the counterexample branch point. -/
theorem counterexample_sqrtDelta : Real.sqrt (glemsDeltaSq (7 / 4) (5 / 4) (13 / 8)) = 57 / 64 := by
  have h : glemsDeltaSq (7 / 4) (5 / 4) (13 / 8) = (57 / 64 : ℝ) ^ 2 := by
    unfold glemsDeltaSq
    norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Right branch value at `c₁`; it differs from the left limit. -/
theorem counterexample_rightValue : glemsMiddleSq (7 / 4) (5 / 4) (13 / 8) = 35 / 32 := by
  unfold glemsMiddleSq
  rw [counterexample_sqrtDelta]
  norm_num

theorem counterexample_branches_disagree :
    glemsFirstSq (7 / 4) (5 / 4) (13 / 8) ≠ glemsMiddleSq (7 / 4) (5 / 4) (13 / 8) := by
  rw [counterexample_leftValue, counterexample_rightValue]
  norm_num

/-- The left limit as `C↑13/8`, not merely a pair of nearby numerical values. -/
theorem counterexample_leftLimit :
    Filter.Tendsto (glemsFirstSq (7 / 4) (5 / 4)) (nhdsWithin (13 / 8) (Set.Iio (13 / 8)))
      (nhds (16 / 25)) := by
  have hc : ContinuousAt (glemsFirstSq (7 / 4) (5 / 4)) (13 / 8) := by
    unfold glemsFirstSq
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have ht := hc.tendsto
  rw [counterexample_leftValue] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- The middle branch is continuous at `c₁`, so its value is the right limit. -/
theorem counterexample_rightLimit :
    Filter.Tendsto (glemsMiddleSq (7 / 4) (5 / 4)) (nhdsWithin (13 / 8) (Set.Ioi (13 / 8)))
      (nhds (35 / 32)) := by
  have hc : ContinuousAt (glemsMiddleSq (7 / 4) (5 / 4)) (13 / 8) := by
    unfold glemsMiddleSq glemsDeltaSq
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have ht := hc.tendsto
  rw [counterexample_rightValue] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- At the second branch point of the same example the middle branch equals the constant branch. -/
theorem counterexample_c2_join : glemsMiddleSq (7 / 4) (5 / 4) 2 = 1 := by
  unfold glemsMiddleSq
  have h : glemsDeltaSq (7 / 4 : ℝ) (5 / 4) 2 = (3 / 4 : ℝ) ^ 2 := by
    unfold glemsDeltaSq
    norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The last branch is constantly one beyond `c₂`. -/
theorem glemsDSq_one_of_c2_le {a b c : ℝ} (h1 : glemsC1Sq a b ≤ glemsC2Sq a b)
    (hc : glemsC2Sq a b ≤ c) : glemsDSq a b c = 1 := by
  unfold glemsDSq
  simp [not_lt_of_ge (le_trans h1 hc), not_lt_of_ge hc]

/-- At `C=1` the first denominator vanishes while its numerator is nonzero for `A≠B`. -/
theorem glemsFirst_singular_at_one {a b : ℝ} (hab : a ≠ b) :
    (1 - 1 : ℝ) ^ 2 = 0 ∧ (a - b) ^ 2 ≠ 0 := by
  exact ⟨by norm_num, pow_ne_zero 2 (sub_ne_zero.mpr hab)⟩

/-- Three-party residual contangle (15), written as the alternating block sum. -/
noncomputable def residualContangle3 (pair block : ℝ) : ℝ := block - 2 * pair

theorem residualContangle3_nonneg {pair block : ℝ} (h : 2 * pair ≤ block) :
    0 ≤ residualContangle3 pair block := by
  unfold residualContangle3
  linarith

end QatlibQuantumEntanglement.Papers.SymGaussGme08
