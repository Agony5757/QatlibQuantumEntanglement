module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlation-tensor GME criteria for three qubits and three qutrits: thresholds and proof-chain checks

ArXiv:2301.06463v1, Theorem 1, Remark 1, Examples 1–3, Theorem 2 and the chains (26), (32). The biseparable
bound `√(1 + 8x²y²) ≤ √3`, the Example 1 threshold `x < 1 − √6/4`, the Example 2 row norms and threshold
`x > 3√3/(√17 + 4√2)` are proved exactly. For Theorem 2 the generators (14) satisfy `tr(λ_mλ_n) = 2δ_mn`
(not the printed `dδ_mn`), so the fully separable state `|−1,−1,−1⟩` has `|t_{−1,−1,−1}| = (2(d−1)/d)^{3/2}`,
which equals the claimed `1` only at `d = 2`, and the closed form printed in that step,
`√(2d³(d−1)³)/4 = (d(d−1)/2)^{3/2}`, is a third value. The last line of (32) evaluates to
`√(d(d−1)(d²−d+2)/2)` instead of the printed `√(d³(d−1)(d²−d+1)/8)`. In Example 3 the listed entries are the
expansion coefficients of (15), `(3/2)³ = 27/8` times the trace values `tr(ρλ⊗λ⊗λ)` used in the proof of
Theorem 2; the printed norm `(27√2 + 3√6)/2 (1−x)` reproduces the stated thresholds `0.69` and `0.54`, whereas
under the trace convention the eight-generator tensor has norm `(4√2 + 4√6/9)(1−x) < 3√21/2` for every `x`, so
Theorem 2 never detects GME there. The trace norms of the mixed-state tensors are stated from direct
computation, not formalised as matrices.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CorrTensGme23

theorem lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hne
  have hle : b ≤ a := le_of_not_gt hne
  have hprod := mul_le_mul hle hle hb ha
  nlinarith

theorem eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a - b) * (a + b) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h1 | h1
  · linarith
  · have h2 : a ^ 2 = 0 := by nlinarith
    have ha0 : a = 0 := by nlinarith [sq_eq_zero_iff.mp h2]
    have hb0 : b = 0 := by linarith
    linarith

/-! ### Theorem 1 for tri-qubit states -/

/-- Cases (2)–(3) of the proof of Theorem 1: `√(1 + 8x²y²) ≤ √3` when `x² + y² = 1`. -/
theorem sqrt_one_add_eight_sq_le_sqrt_three {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    Real.sqrt (1 + 8 * x ^ 2 * y ^ 2) ≤ Real.sqrt 3 := by
  apply Real.sqrt_le_sqrt
  have h2 : (x * y) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  nlinarith [h2]

/-- Remark 1: the bipartite bound `√(mn(m−1)(n−1)/4)` at `m = 2`, `n = 4` is `√6`. -/
theorem remark1_bound : Real.sqrt (2 * 4 * (2 - 1) * (4 - 1) / 4) = Real.sqrt 6 := by
  congr 1
  norm_num

/-! ### Example 1: GHZ state with white noise -/

/-- `√3/(2√2) = √6/4`. -/
theorem sqrt_three_div_two_sqrt_two : Real.sqrt 3 / (2 * Real.sqrt 2) = Real.sqrt 6 / 4 := by
  rw [div_eq_iff (show (2 : ℝ) * Real.sqrt 2 ≠ 0 by positivity), div_mul_eq_mul_div,
    eq_div_iff (show (4 : ℝ) ≠ 0 by norm_num)]
  have hs : (2 * Real.sqrt 3) ^ 2 = (Real.sqrt 6 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    ring
  have h1 : 0 ≤ 2 * Real.sqrt 3 := by positivity
  have h2 : 0 ≤ Real.sqrt 6 * Real.sqrt 2 := by positivity
  have he := eq_of_sq_eq_of_nonneg h1 h2 hs
  have h4 : Real.sqrt 3 * 4 = 2 * (2 * Real.sqrt 3) := by ring
  have h5 : Real.sqrt 6 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 6 * Real.sqrt 2) := by ring
  linarith

/-- `√6/(2√2) = √3/2`. -/
theorem sqrt_six_div_two_sqrt_two : Real.sqrt 6 / (2 * Real.sqrt 2) = Real.sqrt 3 / 2 := by
  rw [div_eq_iff (show (2 : ℝ) * Real.sqrt 2 ≠ 0 by positivity), div_mul_eq_mul_div,
    eq_div_iff (show (2 : ℝ) ≠ 0 by norm_num)]
  have hs : (2 * Real.sqrt 6) ^ 2 = (Real.sqrt 3 * (2 * Real.sqrt 2)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    ring
  have h1 : 0 ≤ 2 * Real.sqrt 6 := by positivity
  have h2 : 0 ≤ Real.sqrt 3 * (2 * Real.sqrt 2) := by positivity
  have he := eq_of_sq_eq_of_nonneg h1 h2 hs
  have h4 : Real.sqrt 6 * 2 = 2 * Real.sqrt 6 := by ring
  linarith

/-- Example 1: `‖T‖_tr = 2√2(1−x)` exceeds `√3` exactly when `x < 1 − √6/4`. -/
theorem example1_threshold_iff (x : ℝ) :
    2 * Real.sqrt 2 * (1 - x) > Real.sqrt 3 ↔ x < 1 - Real.sqrt 6 / 4 := by
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  constructor
  · intro h
    have h' : Real.sqrt 3 / (2 * Real.sqrt 2) < 1 - x :=
      (div_lt_iff₀ hpos).2 (by nlinarith)
    rw [sqrt_three_div_two_sqrt_two] at h'
    linarith
  · intro h
    have h' : Real.sqrt 3 / (2 * Real.sqrt 2) < 1 - x := by
      rw [sqrt_three_div_two_sqrt_two]
      linarith
    have hlt := (div_lt_iff₀ hpos).1 h'
    nlinarith

/-- The comparison threshold `2√2(1−x) > √6` is `x < 1 − √3/2`. -/
theorem example1_comparison_threshold_iff (x : ℝ) :
    2 * Real.sqrt 2 * (1 - x) > Real.sqrt 6 ↔ x < 1 - Real.sqrt 3 / 2 := by
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  constructor
  · intro h
    have h' : Real.sqrt 6 / (2 * Real.sqrt 2) < 1 - x :=
      (div_lt_iff₀ hpos).2 (by nlinarith)
    rw [sqrt_six_div_two_sqrt_two] at h'
    linarith
  · intro h
    have h' : Real.sqrt 6 / (2 * Real.sqrt 2) < 1 - x := by
      rw [sqrt_six_div_two_sqrt_two]
      linarith
    have hlt := (div_lt_iff₀ hpos).1 h'
    nlinarith

theorem sqrt_six_bracket : (2.449 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2.4495 := by
  refine ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

theorem sqrt_three_bracket : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 := by
  refine ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

/-- The Example 1 threshold is `≈ 0.38`, as printed. -/
theorem example1_threshold_bracket :
    (0.38 : ℝ) < 1 - Real.sqrt 6 / 4 ∧ 1 - Real.sqrt 6 / 4 < 0.39 := by
  obtain ⟨h1, h2⟩ := sqrt_six_bracket
  constructor <;> nlinarith

/-- The comparison threshold is `≈ 0.13`, as printed. -/
theorem example1_comparison_threshold_bracket :
    (0.13 : ℝ) < 1 - Real.sqrt 3 / 2 ∧ 1 - Real.sqrt 3 / 2 < 0.14 := by
  obtain ⟨h1, h2⟩ := sqrt_three_bracket
  constructor <;> nlinarith

/-! ### Example 2: generalised W state with white noise -/

/-- The correlation matrix (13) of Example 2: `t_{ijk}` with row `i` and column `(j, k)`
(`t₁₁₁ = −x`, `t₁₂₂ = t₁₃₃ = t₂₁₂ = t₂₂₁ = t₃₁₃ = t₃₃₁ = 2x/3`). -/
noncomputable def example2T (x : ℝ) (i j k : Fin 3) : ℝ :=
  (if i = 0 ∧ j = 0 ∧ k = 0 then -x else 0)
  + (if i = 0 ∧ j = 1 ∧ k = 1 then 2 * x / 3 else 0)
  + (if i = 0 ∧ j = 2 ∧ k = 2 then 2 * x / 3 else 0)
  + (if i = 1 ∧ j = 0 ∧ k = 1 then 2 * x / 3 else 0)
  + (if i = 1 ∧ j = 1 ∧ k = 0 then 2 * x / 3 else 0)
  + (if i = 2 ∧ j = 0 ∧ k = 2 then 2 * x / 3 else 0)
  + (if i = 2 ∧ j = 2 ∧ k = 0 then 2 * x / 3 else 0)

/-- Squared row norms: `17x²/9` for the first row and `8x²/9` for the other two. -/
theorem example2RowSq (x : ℝ) (i : Fin 3) :
    (∑ j : Fin 3, ∑ k : Fin 3, (example2T x i j k) ^ 2)
      = if i = 0 then 17 * x ^ 2 / 9 else 8 * x ^ 2 / 9 := by
  fin_cases i <;> simp [example2T, Fin.sum_univ_three] <;> ring

/-- The rows have disjoint column supports, so the Gram matrix `TTᵀ` is diagonal. -/
theorem example2Gram (x : ℝ) (i i' : Fin 3) :
    (∑ j : Fin 3, ∑ k : Fin 3, example2T x i j k * example2T x i' j k)
      = if i = i' then (∑ j : Fin 3, ∑ k : Fin 3, (example2T x i j k) ^ 2) else 0 := by
  fin_cases i <;> fin_cases i' <;> simp [example2T, Fin.sum_univ_three] <;> ring

/-- Row norm of the first row for `x ≥ 0`: `x√17/3`. -/
theorem example2RowNorm_zero {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, (example2T x 0 j k) ^ 2) = x * Real.sqrt 17 / 3 := by
  have hs : 0 ≤ x * Real.sqrt 17 / 3 := by positivity
  have h := example2RowSq x 0
  norm_num at h
  rw [h, show 17 * x ^ 2 / 9 = (x * Real.sqrt 17 / 3) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring,
    Real.sqrt_sq hs]

/-- Row norms of the other two rows for `x ≥ 0`: `2√2x/3`. -/
theorem example2RowNorm_one {x : ℝ} (hx : 0 ≤ x) {i : Fin 3} (hi : i ≠ 0) :
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, (example2T x i j k) ^ 2) = 2 * Real.sqrt 2 * x / 3 := by
  have hs : 0 ≤ 2 * Real.sqrt 2 * x / 3 := by positivity
  have h := example2RowSq x i
  norm_num [hi] at h
  rw [h, show 8 * x ^ 2 / 9 = (2 * Real.sqrt 2 * x / 3) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring,
    Real.sqrt_sq hs]

/-- The printed trace norm `(4√2 + √17)x/3`: the sum of the row norms of the three orthogonal rows. -/
noncomputable def example2Norm (x : ℝ) : ℝ := x * (Real.sqrt 17 + 4 * Real.sqrt 2) / 3

theorem example2RowNormSum {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, (example2T x 0 j k) ^ 2)
      + Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, (example2T x 1 j k) ^ 2)
      + Real.sqrt (∑ j : Fin 3, ∑ k : Fin 3, (example2T x 2 j k) ^ 2) = example2Norm x := by
  rw [example2RowNorm_zero hx, example2RowNorm_one hx (by decide), example2RowNorm_one hx (by decide)]
  unfold example2Norm
  ring

theorem example2_threshold_iff (x : ℝ) :
    example2Norm x > Real.sqrt 3 ↔ 3 * Real.sqrt 3 / (Real.sqrt 17 + 4 * Real.sqrt 2) < x := by
  have hden : (0 : ℝ) < Real.sqrt 17 + 4 * Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hden]
  unfold example2Norm
  constructor <;> intro h <;> nlinarith

theorem sqrt_brackets :
    (1.73205 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.73206 ∧ (4.1231 : ℝ) < Real.sqrt 17
      ∧ Real.sqrt 17 < 4.12311 ∧ (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  refine ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num),
    (Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num),
    (Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

/-- The exact Example 2 threshold lies in `(0.5313, 0.5314)`; the printed `0.5314` rounds it upward. -/
theorem example2_threshold_bracket :
    (0.5313 : ℝ) < 3 * Real.sqrt 3 / (Real.sqrt 17 + 4 * Real.sqrt 2)
      ∧ 3 * Real.sqrt 3 / (Real.sqrt 17 + 4 * Real.sqrt 2) < 0.5314 := by
  obtain ⟨h3a, h3b, h17a, h17b, h2a, h2b⟩ := sqrt_brackets
  have hden : (0 : ℝ) < Real.sqrt 17 + 4 * Real.sqrt 2 := by positivity
  constructor
  · exact (lt_div_iff₀ hden).2 (by nlinarith)
  · exact (div_lt_iff₀ hden).2 (by nlinarith)

/-! ### Theorem 2: the proof chain of (26) and (32) -/

/-- The fully separable state `|−1,−1,−1⟩` under the normalisation (14):
`⟨−1|λ_{−1}|−1⟩ = −√(2(d−1)/d)`, hence `|t_{−1,−1,−1}| = (2(d−1)/d)^{3/2}`. -/
noncomputable def productStateCorrelation (d : ℝ) : ℝ :=
  (2 * (d - 1) / d) * Real.sqrt (2 * (d - 1) / d)

/-- The bound of Theorem 2. -/
noncomputable def theorem2Bound (d : ℝ) : ℝ :=
  Real.sqrt (d ^ 3 * (d - 1) * (d ^ 2 - d + 1) / 8)

/-- The last line of (32) before its final equality, with `4·(1/2)² = 1` inserted. -/
noncomputable def chainLastLine (d : ℝ) : ℝ :=
  Real.sqrt (d ^ 2 * (d - 1) / 2) * Real.sqrt (2 / d + d - 1)

theorem productStateCorrelation_two : productStateCorrelation 2 = 1 := by
  unfold productStateCorrelation
  norm_num

theorem one_le_sqrt_ratio {d : ℝ} (hd : 2 ≤ d) : 1 ≤ Real.sqrt (2 * (d - 1) / d) := by
  have hd0 : 0 < d := by linarith
  have hlt : 1 ≤ 2 * (d - 1) / d := by
    rw [le_div_iff₀ hd0]
    nlinarith
  have hs := Real.sqrt_le_sqrt hlt
  rwa [Real.sqrt_one] at hs

theorem one_lt_sqrt_ratio {d : ℝ} (hd : 2 < d) : 1 < Real.sqrt (2 * (d - 1) / d) := by
  have hd0 : 0 < d := by linarith
  have hlt : 1 < 2 * (d - 1) / d := by
    rw [lt_div_iff₀ hd0]
    nlinarith
  have hs := Real.sqrt_lt_sqrt (by norm_num) hlt
  rwa [Real.sqrt_one] at hs

/-- For `d ≥ 2` the step (1) of the proof of Theorem 2 gives `(2(d−1)/d)^{3/2} ≥ 1`. -/
theorem one_le_productStateCorrelation {d : ℝ} (hd : 2 ≤ d) : 1 ≤ productStateCorrelation d := by
  have hd0 : 0 < d := by linarith
  have ha : 1 ≤ 2 * (d - 1) / d := by
    rw [le_div_iff₀ hd0]
    nlinarith
  have hq := one_le_sqrt_ratio hd
  have hb : 0 ≤ 2 * (d - 1) / d := by positivity
  unfold productStateCorrelation
  have hmul : 1 * 1 ≤ 2 * (d - 1) / d * Real.sqrt (2 * (d - 1) / d) :=
    mul_le_mul ha hq (by norm_num : (0 : ℝ) ≤ 1) hb
  nlinarith

/-- The claimed `‖T‖_tr = 1` for the fully separable state holds only for `d = 2`. -/
theorem productStateCorrelation_ne_one {d : ℝ} (hd : 2 < d) : productStateCorrelation d ≠ 1 := by
  have hd0 : 0 < d := by linarith
  have ha : 1 < 2 * (d - 1) / d := by
    rw [lt_div_iff₀ hd0]
    nlinarith
  have hq := one_lt_sqrt_ratio hd
  have hlt : 1 < 2 * (d - 1) / d * Real.sqrt (2 * (d - 1) / d) := by
    nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hq)]
  unfold productStateCorrelation
  intro h
  linarith

/-- The closed form printed in step (1) of the proof of Theorem 2:
`t_{−1,−1,−1} = −√(2d³(d−1)³)/4`. -/
noncomputable def printedCase1Value (d : ℝ) : ℝ := Real.sqrt (2 * d ^ 3 * (d - 1) ^ 3) / 4

theorem printedCase1Value_nonneg {d : ℝ} (_hd : 1 ≤ d) : 0 ≤ printedCase1Value d := by
  unfold printedCase1Value
  positivity

/-- `√(2d³(d−1)³)/4 = (d(d−1)/2)·√(d(d−1)/2) = (d(d−1)/2)^{3/2}`, a third value distinct from both
the trace value `(2(d−1)/d)^{3/2}` and the claimed `1`. -/
theorem printedCase1Value_eq {d : ℝ} (_hd : 1 ≤ d) :
    printedCase1Value d = d * (d - 1) / 2 * Real.sqrt (d * (d - 1) / 2) := by
  have hc : 0 ≤ d * (d - 1) / 2 := by
    have hd1 : 0 ≤ d - 1 := by linarith
    positivity
  unfold printedCase1Value
  have h1 : 2 * d ^ 3 * (d - 1) ^ 3 = 16 * (d * (d - 1) / 2) ^ 3 := by
    field_simp
    ring
  have h2 : (d * (d - 1) / 2) ^ 3 = (d * (d - 1) / 2) * (d * (d - 1) / 2) ^ 2 := by ring
  rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), h2, Real.sqrt_mul hc, Real.sqrt_sq hc]
  field_simp

theorem printedCase1Value_three : printedCase1Value 3 = 3 * Real.sqrt 3 := by
  rw [printedCase1Value_eq (by norm_num : (1 : ℝ) ≤ 3)]
  norm_num

/-- The claimed `‖T‖_tr = 1` holds for the printed closed form only at `d = 2`. -/
theorem printedCase1Value_ne_one {d : ℝ} (hd : 2 < d) : printedCase1Value d ≠ 1 := by
  have h := printedCase1Value_eq (by linarith : (1 : ℝ) ≤ d)
  have h1 : 1 < d * (d - 1) / 2 := by
    have hd0 : 0 < d := by linarith
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hpos : 0 < Real.sqrt (d * (d - 1) / 2) := Real.sqrt_pos.2 (by nlinarith)
  have hs : 1 ≤ Real.sqrt (d * (d - 1) / 2) := by
    have := Real.sqrt_le_sqrt h1.le
    rwa [Real.sqrt_one] at this
  rw [h]
  intro heq
  have hprod : 0 < d * (d - 1) / 2 * Real.sqrt (d * (d - 1) / 2) := mul_pos (by linarith) hpos
  nlinarith

/-- For `d ≠ 2` the printed closed form differs from the trace value `(2(d−1)/d)^{3/2}` of the
generators (14); at `d = 3` they are `3√3 ≈ 5.20` and `8/(3√3) ≈ 1.54`. -/
theorem printedCase1Value_ne_productState {d : ℝ} (hd : 2 < d) :
    printedCase1Value d ≠ productStateCorrelation d := by
  have hd0 : 0 < d := by linarith
  have h1 : 0 < d - 1 := by linarith
  unfold printedCase1Value productStateCorrelation
  intro heq
  have hsq : (Real.sqrt (2 * d ^ 3 * (d - 1) ^ 3) / 4) ^ 2 =
      (2 * (d - 1) / d * Real.sqrt (2 * (d - 1) / d)) ^ 2 := by rw [heq]
  rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * d ^ 3 * (d - 1) ^ 3), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (d - 1) / d)] at hsq
  have hdne : d ≠ 0 := ne_of_gt hd0
  field_simp [hdne] at hsq
  norm_num at hsq
  have key : d ^ 6 = 2 ^ (6 : ℕ) := by
    norm_num
    linarith
  have := (pow_left_inj₀ hd0.le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (6 : ℕ) ≠ 0)).1 key
  linarith

theorem chainLastLine_eq {d : ℝ} (hd : 2 ≤ d) :
    chainLastLine d = Real.sqrt (d * (d - 1) * (d ^ 2 - d + 2) / 2) := by
  have hd0 : 0 < d := by linarith
  unfold chainLastLine
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (sq_nonneg d) (by linarith)) (by norm_num))]
  congr 1
  field_simp [ne_of_gt hd0]
  ring

theorem theorem2Bound_two : theorem2Bound 2 = Real.sqrt 3 := by
  unfold theorem2Bound
  congr 1
  norm_num

theorem chainLastLine_two : chainLastLine 2 = 2 := by
  rw [chainLastLine_eq (by norm_num),
    show (2 : ℝ) * (2 - 1) * (2 ^ 2 - 2 + 2) / 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- At `d = 2` the final equality of (32) fails: the chain gives `2`, the printed bound is `√3 < 2`. -/
theorem chainLastLine_two_ne_theorem2Bound : chainLastLine 2 ≠ theorem2Bound 2 := by
  rw [chainLastLine_two, theorem2Bound_two]
  intro h
  have hlt : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [← h] at hlt
  exact lt_irrefl _ hlt

theorem chainLastLine_nonneg (d : ℝ) : 0 ≤ chainLastLine d := by
  unfold chainLastLine
  positivity

theorem theorem2Bound_nonneg (d : ℝ) : 0 ≤ theorem2Bound d := Real.sqrt_nonneg _

theorem sq_sub_chainLastLine_sq {d : ℝ} (hd : 2 ≤ d) :
    theorem2Bound d ^ 2 - chainLastLine d ^ 2
      = d * (d - 1) * (d ^ 4 - d ^ 3 - 3 * d ^ 2 + 4 * d - 8) / 8 := by
  have hd0 : 0 < d := by linarith
  have hp1 : 0 < d ^ 2 - d + 1 := by nlinarith [sq_nonneg (d - 1 / 2)]
  have hp2 : 0 < d ^ 2 - d + 2 := by nlinarith [sq_nonneg (d - 1 / 2)]
  have hn1 : 0 ≤ d ^ 3 * (d - 1) * (d ^ 2 - d + 1) / 8 :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hd0.le 3) (by linarith)) hp1.le) (by norm_num)
  have hn2 : 0 ≤ d * (d - 1) * (d ^ 2 - d + 2) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hd0.le (by linarith)) hp2.le) (by norm_num)
  rw [chainLastLine_eq hd, Real.sq_sqrt hn2]
  unfold theorem2Bound
  rw [Real.sq_sqrt hn1]
  ring

/-- For `d ≥ 3` the printed bound is strictly larger than the value produced by the chain (32). -/
theorem chainLastLine_lt_theorem2Bound {d : ℝ} (hd : 3 ≤ d) : chainLastLine d < theorem2Bound d := by
  have hd0 : 0 < d := by linarith
  have hd2 : 2 ≤ d := by linarith
  have hdiff := sq_sub_chainLastLine_sq hd2
  have e1 : 0 ≤ d ^ 3 * (d - 3) := mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ d ^ 2 * (2 * d - 3) := mul_nonneg (sq_nonneg d) (by linarith)
  have e3 : (0 : ℝ) ≤ 4 * d - 8 := by linarith
  have hP : 0 < d ^ 4 - d ^ 3 - 3 * d ^ 2 + 4 * d - 8 := by
    nlinarith [e1, e2, e3]
  have hprod : 0 < d * (d - 1) / 8 * (d ^ 4 - d ^ 3 - 3 * d ^ 2 + 4 * d - 8) :=
    mul_pos (div_pos (mul_pos hd0 (by linarith)) (by norm_num)) hP
  apply lt_of_sq_lt_sq_of_nonneg (chainLastLine_nonneg d) (theorem2Bound_nonneg d)
  linarith

theorem chainLastLine_three : chainLastLine 3 = Real.sqrt 24 := by
  rw [chainLastLine_eq (by norm_num)]
  norm_num

theorem theorem2Bound_three : theorem2Bound 3 = Real.sqrt (189 / 4) := by
  unfold theorem2Bound
  congr 1
  norm_num

/-! ### Example 3: three-qutrit generalised GHZ state with white noise -/

/-- Norm printed in Example 3: `‖T‖_tr = (27√2 + 3√6)/2 · (1 − x)`. -/
noncomputable def example3Norm (x : ℝ) : ℝ := (27 * Real.sqrt 2 + 3 * Real.sqrt 6) / 2 * (1 - x)

/-- Trace-convention correlation tensor of `ρ = (x/27)1 + (1−x)|GGHZ⟩⟨GGHZ|` on the eight nontrivial
generators (14), `t_{fgh} = tr(ρ λ_f ⊗ λ_g ⊗ λ_h) = (1−x)⟨GGHZ|λ_f ⊗ λ_g ⊗ λ_h|GGHZ⟩`: the nonzero
entries are `2/(3√3)` for `(1,1,2)`, `(1,2,1)`, `(2,1,1)`, `−2/(3√3)` for `(2,2,2)`, `2/3` for the
three `(σ,σ,σ)` and `−2/3` for the six `(σ,τ,τ)`-type entries pairing a symmetric with an antisymmetric
generator; the rows are mutually orthogonal with norms `2√6/9` (twice) and `2√2/3` (six times), so
`‖T‖_tr = 4√6/9 + 4√2` (direct computation). -/
noncomputable def example3TraceNorm (x : ℝ) : ℝ := (4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9) * (1 - x)

theorem example3Norm_nonneg {x : ℝ} (hx : x ≤ 1) : 0 ≤ example3Norm x := by
  unfold example3Norm
  positivity

theorem example3TraceNorm_nonneg {x : ℝ} (hx : x ≤ 1) : 0 ≤ example3TraceNorm x := by
  unfold example3TraceNorm
  positivity

/-- The printed entries are the expansion coefficients of (15): `(3/2)³ = 27/8` times the trace
values, e.g. `(27/8)·(2/3) = 9/4` and `(27/8)·2/(3√3) = 3√3/4`. -/
theorem example3_printedEntry_sym : (27 / 8 : ℝ) * (2 / 3) = 9 / 4 := by norm_num

theorem example3_printedEntry_diag : (27 / 8 : ℝ) * (2 / (3 * Real.sqrt 3)) = 3 * Real.sqrt 3 / 4 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The printed norm is `(27/8)` times the trace-convention norm. -/
theorem example3Norm_eq (x : ℝ) : example3Norm x = 27 / 8 * example3TraceNorm x := by
  unfold example3Norm example3TraceNorm
  have h : (27 * Real.sqrt 2 + 3 * Real.sqrt 6) / 2 = 27 / 8 * (4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9) := by
    ring
  rw [h]
  ring

theorem sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem sqrt_six_bounds : (2.4494 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2.4495 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem sqrt_twentyone_bounds : (4.5825 : ℝ) < Real.sqrt 21 ∧ Real.sqrt 21 < 4.5826 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem sqrt_108_bounds : (10.392 : ℝ) < Real.sqrt 108 ∧ Real.sqrt 108 < 10.393 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem theorem2Bound_three_alt : theorem2Bound 3 = 3 * Real.sqrt 21 / 2 := by
  have h : theorem2Bound 3 = Real.sqrt (189 / 4) := by
    unfold theorem2Bound
    norm_num
  rw [h, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 189) 4, show (189 : ℝ) = 9 * 21 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show (9 : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Under the trace convention of the proof of Theorem 2 the eight-generator norm at `x = 0` is
`4√2 + 4√6/9 ≈ 6.746`, below the Theorem 2 bound `3√21/2 ≈ 6.874`. -/
theorem example3TraceNorm_zero_lt_bound : example3TraceNorm 0 < theorem2Bound 3 := by
  rw [theorem2Bound_three_alt]
  have h2 := sqrt_two_bounds
  have h6 := sqrt_six_bounds
  have h21 := sqrt_twentyone_bounds
  unfold example3TraceNorm
  norm_num
  nlinarith

/-- Hence Theorem 2 never certifies GME for this `ρ`: `‖T‖_tr ≤ 4√2 + 4√6/9 < 3√21/2` for all
`x ∈ [0,1]`. -/
theorem example3TraceNorm_never {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    ¬ example3TraceNorm x > theorem2Bound 3 := by
  have h := example3TraceNorm_zero_lt_bound
  have hcoef : 0 ≤ 4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9 := by positivity
  unfold example3TraceNorm at h ⊢
  have hle : (4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9) * (1 - x) ≤
      (4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9) * 1 := by
    apply mul_le_mul_of_nonneg_left _ hcoef
    linarith
  norm_num at hle
  linarith

/-- With the printed norm the printed threshold `x < 0.69` is reproduced: the norm at `0.69`
still exceeds the Theorem 2 bound. -/
theorem example3Norm_at_069_gt_bound : theorem2Bound 3 < example3Norm 0.69 := by
  rw [theorem2Bound_three_alt]
  have h2 := sqrt_two_bounds
  have h6 := sqrt_six_bounds
  have h21 := sqrt_twentyone_bounds
  unfold example3Norm
  norm_num
  nlinarith

/-- ... and at `0.70` it does not. -/
theorem example3Norm_at_070_lt_bound : example3Norm 0.7 < theorem2Bound 3 := by
  rw [theorem2Bound_three_alt]
  have h2 := sqrt_two_bounds
  have h6 := sqrt_six_bounds
  have h21 := sqrt_twentyone_bounds
  unfold example3Norm
  norm_num
  nlinarith

/-- With the printed norm the Ref. [29] threshold `x < 0.54` is likewise reproduced. -/
theorem example3Norm_at_054_gt_refBound : Real.sqrt 108 < example3Norm 0.54 := by
  have h2 := sqrt_two_bounds
  have h6 := sqrt_six_bounds
  have h108 := sqrt_108_bounds
  unfold example3Norm
  norm_num
  nlinarith

theorem example3Norm_at_055_lt_refBound : example3Norm 0.55 < Real.sqrt 108 := by
  have h2 := sqrt_two_bounds
  have h6 := sqrt_six_bounds
  have h108 := sqrt_108_bounds
  unfold example3Norm
  norm_num
  nlinarith

/-- Under the trace convention the Ref. [29] bound `6√3` is never exceeded either. -/
theorem example3TraceNorm_never_refBound {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    ¬ example3TraceNorm x > Real.sqrt 108 := by
  have h2 := sqrt_two_bounds
  have h6 := sqrt_six_bounds
  have h108 := sqrt_108_bounds
  have hcoef : 0 ≤ 4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9 := by positivity
  unfold example3TraceNorm
  have hle : (4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9) * (1 - x) ≤
      (4 * Real.sqrt 2 + 4 * Real.sqrt 6 / 9) * 1 := by
    apply mul_le_mul_of_nonneg_left _ hcoef
    linarith
  norm_num at hle
  nlinarith

/-- The generators (14) obey `tr(λ₁λ₁) = 1² + (−1)² = 2` for every `d`, not the printed `d`. -/
theorem lambda1_trace_sq : (1 : ℝ) ^ 2 + (-1) ^ 2 = 2 := by norm_num

theorem lambda1_trace_sq_ne_d {d : ℝ} (hd : 3 ≤ d) : (2 : ℝ) ≠ d := by linarith

end QatlibQuantumEntanglement.Papers.CorrTensGme23
