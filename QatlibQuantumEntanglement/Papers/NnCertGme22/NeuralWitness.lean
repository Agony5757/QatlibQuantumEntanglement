module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite thresholds and overlap bounds used by the neural GME certificate

ArXiv:2210.13837v2, Sec. III.A.2. The white-noise parameter of the GHZ-Werner family is
`2^(n−1)/(2^n−1)`, hence `4/7` and `8/15` for three and four qubits. For a product state
across any one-party versus two-party cut, direct Cauchy–Schwarz bounds give squared overlap
at most `1/2` with GHZ and `2/3` with W, with explicit product-state maximizers. The neural
network training accuracies, empirical thresholds and density-matrix criterion (3) are outside
this finite development.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.NnCertGme22

/-- White-noise weight at the exact GME threshold quoted in Sec. III.A.2. -/
noncomputable def ghzWernerThreshold (n : ℕ) : ℝ := 1 / (2 * (1 - (1 / 2 : ℝ) ^ n))

/-- The threshold simplifies to `2^(n−1)/(2^n−1)` for positive `n`. -/
theorem ghzWernerThreshold_eq (n : ℕ) (hn : 0 < n) :
    ghzWernerThreshold n = (2 : ℝ) ^ (n - 1) / (2 ^ n - 1) := by
  unfold ghzWernerThreshold
  have h2 : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
  have hn1 : 1 ≤ n := hn
  have hpow : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn1]
  have hne : (2 : ℝ) ^ n - 1 ≠ 0 := by
    have : 1 < (2 : ℝ) ^ n := by
      simpa using (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hn)
    linarith
  rw [div_pow, one_pow]
  norm_num
  field_simp
  nlinarith

theorem ghzWernerThreshold_three : ghzWernerThreshold 3 = 4 / 7 := by
  norm_num [ghzWernerThreshold]

theorem ghzWernerThreshold_four : ghzWernerThreshold 4 = 8 / 15 := by
  norm_num [ghzWernerThreshold]

/-- The printed three-decimal values are consistent with the exact thresholds. -/
theorem threshold_printed_values :
    5710 / 10000 < ghzWernerThreshold 3 ∧ ghzWernerThreshold 3 < 5715 / 10000 ∧
      5330 / 10000 < ghzWernerThreshold 4 ∧ ghzWernerThreshold 4 < 5335 / 10000 := by
  rw [ghzWernerThreshold_three, ghzWernerThreshold_four]
  norm_num

/-- Squared GHZ overlap with `(|a,b⟩) ⊗ (c|00⟩+d|11⟩)` in a fixed bipartition. -/
noncomputable def ghzProductOverlapSq (a b c d : ℝ) : ℝ := (a * c + b * d) ^ 2 / 2

/-- The GHZ biseparable-overlap bound follows from the two-dimensional Cauchy identity. -/
theorem ghzProductOverlapSq_le_half (a b c d : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) :
    ghzProductOverlapSq a b c d ≤ 1 / 2 := by
  unfold ghzProductOverlapSq
  have hcs : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  rw [ha, hc, one_mul] at hcs
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- The state `|+⟩⊗|Φ⁺⟩` attains the GHZ bound. -/
theorem ghzProductOverlapSq_attained :
    ghzProductOverlapSq (1 / Real.sqrt 2) (1 / Real.sqrt 2)
      (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 1 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold ghzProductOverlapSq
  field_simp
  nlinarith

/-- Squared W overlap with a general real product vector across a `1|23` cut. Here `c,d,e,f`
are the coefficients of `|00⟩,|01⟩,|10⟩,|11⟩` on the two-party side. -/
noncomputable def wProductOverlapSq (a b c d e _f : ℝ) : ℝ :=
  (a * d + a * e + b * c) ^ 2 / 3

/-- The W biseparable-overlap bound, including the unused fourth coefficient on the two-party side. -/
theorem wProductOverlapSq_le_two_thirds (a b c d e f : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 1) :
    wProductOverlapSq a b c d e f ≤ 2 / 3 := by
  unfold wProductOverlapSq
  have hcs : (a * d + a * e + b * c) ^ 2 ≤
      (a ^ 2 + a ^ 2 + b ^ 2) * (d ^ 2 + e ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a * e - a * d), sq_nonneg (a * c - b * d),
      sq_nonneg (a * c - b * e)]
  have hx : a ^ 2 + a ^ 2 + b ^ 2 ≤ 2 := by nlinarith
  have hy : d ^ 2 + e ^ 2 + c ^ 2 ≤ 1 := by nlinarith [sq_nonneg f]
  have hy0 : 0 ≤ d ^ 2 + e ^ 2 + c ^ 2 := by positivity
  have hmul := mul_le_mul hx hy hy0 (by norm_num : (0 : ℝ) ≤ 2)
  have hcs' : (a * d + a * e + b * c) ^ 2 ≤ 2 := le_trans hcs (by norm_num at hmul ⊢; exact hmul)
  linarith

/-- The product state `|0⟩⊗(|01⟩+|10⟩)/√2` attains the W bound. -/
theorem wProductOverlapSq_attained :
    wProductOverlapSq 1 0 0 (1 / Real.sqrt 2) (1 / Real.sqrt 2) 0 = 2 / 3 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold wProductOverlapSq
  field_simp
  nlinarith

/-- Both maximizing vectors satisfy the normalization hypotheses of the two bounds. -/
theorem maximizers_normalized :
    (1 / Real.sqrt 2 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 ∧
      (0 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 + 0 ^ 2 = 1 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> field_simp <;> nlinarith

end QatlibQuantumEntanglement.Papers.NnCertGme22
