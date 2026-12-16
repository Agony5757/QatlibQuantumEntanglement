module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of the two regularized quantum Hoeffding divergences

ArXiv:2601.10190v3, Theorem 6: for the explicit diagonal states
`ρ = diag(3/4, 1/4, 0)` and `σ = diag(1/4, 1/4, 1/2)`, the regularized Umegaki relative entropy
`D∞ = (3/4) log₂ 3` exceeds `r = 1`, the second regularized Hoeffding variant is strictly bounded
by `1 - (1/2) log₂ 3` on `(0, 1)`, whereas the first variant is unbounded above for every `n ≥ 1`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpDistill26

/-- Petz Rényi relative entropy `d_α = log₂((3^α + 1) / 4) / (α - 1)` of the Theorem 6
counterexample pair `ρ = diag(3/4, 1/4, 0)`, `σ = diag(1/4, 1/4, 1/2)`. -/
noncomputable def petzCounter (α : ℝ) : ℝ :=
  Real.logb 2 ((3 ^ α + 1) / 4) / (α - 1)

/-- Second-variant objective `((α - 1) / α) * (1 - d_α)` evaluated at `r = 1`. -/
noncomputable def secondVariant (α : ℝ) : ℝ :=
  ((α - 1) / α) * (1 - petzCounter α)

/-- First-variant objective `((α - 1) / α) * (n - (n * d_α + 1))` at blocklength `n` and `r = 1`. -/
noncomputable def firstVariant (n : ℕ) (α : ℝ) : ℝ :=
  ((α - 1) / α) * ((n : ℝ) - ((n : ℝ) * petzCounter α + 1))

/-- Exact Petz trace expression `Tr(ρ^α σ^(1 - α)) = (3^α + 1) / 4` on the support of `ρ`. -/
theorem petz_trace_counter (α : ℝ) :
    (3 / 4 : ℝ) ^ α * (1 / 4 : ℝ) ^ (1 - α) + (1 / 4 : ℝ) ^ α * (1 / 4 : ℝ) ^ (1 - α) =
      (3 ^ α + 1) / 4 := by
  have h1 : (3 / 4 : ℝ) ^ α = (3 : ℝ) ^ α / (4 : ℝ) ^ α :=
    Real.div_rpow (by norm_num) (by norm_num) α
  have h2 : (1 / 4 : ℝ) ^ α = 1 / (4 : ℝ) ^ α := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have h3 : (1 / 4 : ℝ) ^ (1 - α) = 1 / (4 : ℝ) ^ (1 - α) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have hmul : (4 : ℝ) ^ α * (4 : ℝ) ^ (1 - α) = 4 := by
    rw [← Real.rpow_add (by norm_num), show α + (1 - α) = 1 by ring, Real.rpow_one]
  rw [h1, h2, h3]
  have h4a : (4 : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) α)
  have h4b : (4 : ℝ) ^ (1 - α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) (1 - α))
  calc
    (3 : ℝ) ^ α / (4 : ℝ) ^ α * (1 / (4 : ℝ) ^ (1 - α)) +
        1 / (4 : ℝ) ^ α * (1 / (4 : ℝ) ^ (1 - α))
        = ((3 : ℝ) ^ α + 1) / ((4 : ℝ) ^ α * (4 : ℝ) ^ (1 - α)) := by field_simp [h4a, h4b]
    _ = ((3 : ℝ) ^ α + 1) / 4 := by rw [hmul]

/-- Exact Umegaki relative entropy `D(ρ ‖ σ) = (3/4) log₂ 3` of the counterexample states. -/
theorem umegaki_counter :
    (3 / 4 : ℝ) * Real.logb 2 ((3 / 4 : ℝ) / (1 / 4 : ℝ)) +
      (1 / 4 : ℝ) * Real.logb 2 ((1 / 4 : ℝ) / (1 / 4 : ℝ)) =
      (3 / 4 : ℝ) * Real.logb 2 3 := by
  have h1 : (3 / 4 : ℝ) / (1 / 4 : ℝ) = 3 := by norm_num
  have h2 : (1 / 4 : ℝ) / (1 / 4 : ℝ) = 1 := by norm_num
  rw [h1, h2, Real.logb_one, mul_zero, add_zero]

/-- The rate `r = 1` lies strictly inside `(0, D∞)` because `2⁴ = 16 < 27 = 3³`, hence
`1 < (3 / 4) log₂ 3`. -/
theorem rate_one_lt_umegaki : (1 : ℝ) < (3 / 4 : ℝ) * Real.logb 2 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb]
  have hlt : 4 * Real.log 2 < 3 * Real.log 3 := by
    have hpow : (2 : ℝ) ^ 4 < (3 : ℝ) ^ 3 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  rw [show (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) = (3 * Real.log 3) / (4 * Real.log 2) by ring,
    one_lt_div (by positivity)]
  exact hlt

/-- Algebraic simplification of the second-variant objective for `α ∈ (0, 1)`. -/
theorem secondVariant_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    secondVariant α = (α + 1 - Real.logb 2 (3 ^ α + 1)) / α := by
  have hne : α - 1 ≠ 0 := by linarith
  have hpos : 0 < (3 : ℝ) ^ α + 1 := by positivity
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hdiv : Real.logb 2 ((3 ^ α + 1) / 4) = Real.logb 2 (3 ^ α + 1) - 2 := by
    rw [Real.logb_div (ne_of_gt hpos) (by norm_num), hlog4]
  unfold secondVariant petzCounter
  rw [hdiv]
  field_simp [hne, ne_of_gt hα0]
  ring

/-- Every `α ∈ (0, 1)` satisfies `secondVariant α < 1 - (1/2) log₂ 3` via AM-GM
`2 · 3^(α/2) < 3^α + 1`. -/
theorem secondVariant_lt_limit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    secondVariant α < 1 - (1 / 2 : ℝ) * Real.logb 2 3 := by
  rw [secondVariant_eq hα0 hα1, div_lt_iff₀ hα0]
  have h3pos : 0 < (3 : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ (α / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hsq : ((3 : ℝ) ^ (α / 2)) ^ 2 = (3 : ℝ) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hamgm : 2 * (3 : ℝ) ^ (α / 2) < (3 : ℝ) ^ α + 1 := by
    have h0 : 0 < ((3 : ℝ) ^ (α / 2) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [hsq]
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hamgm
  rw [Real.logb_mul (by norm_num) (ne_of_gt h3pos), Real.logb_self_eq_one (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlog
  linarith

/-- Decomposition separating the first variant from the second variant by the boundary term
`(1 - α) / α`. -/
theorem firstVariant_eq (n : ℕ) {α : ℝ} (hα0 : 0 < α) :
    firstVariant n α = (n : ℝ) * secondVariant α + (1 - α) / α := by
  unfold firstVariant secondVariant
  field_simp [ne_of_gt hα0]
  ring

private theorem rpow_le_weighted_linear {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1) :
    a ^ α ≤ α * a + (1 - α) := by
  set c : ℝ := α * a + (1 - α) with hc_def
  have hc : 0 < c := by nlinarith
  have h1 : Real.log (a / c) ≤ a / c - 1 := Real.log_le_sub_one_of_pos (div_pos ha hc)
  have h2 : Real.log (1 / c) ≤ 1 / c - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hc)
  have hlin : α * (a / c - 1) + (1 - α) * (1 / c - 1) = 0 := by
    have hne : c ≠ 0 := ne_of_gt hc
    field_simp [hne]
    rw [hc_def]
    ring
  have hcomb : α * Real.log (a / c) + (1 - α) * Real.log (1 / c) ≤ 0 := by
    have ha1 := mul_le_mul_of_nonneg_left h1 hα0.le
    have ha2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - α by linarith)
    linarith
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hc), Real.log_div one_ne_zero (ne_of_gt hc),
    Real.log_one] at hcomb
  have hlog : α * Real.log a ≤ Real.log c := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hc] at hexp
  have hrpow : a ^ α = Real.exp (Real.log a * α) := Real.rpow_def_of_pos ha α
  rw [hrpow, mul_comm]
  exact hexp

/-- Nonnegativity of `secondVariant α` on `(0, 1)`, proved via the weighted linear inequality
`a^α ≤ α a + (1 - α)` giving `(3/2)^α + (1/2)^α ≤ 2` and hence `3^α + 1 ≤ 2^(α + 1)`. -/
theorem secondVariant_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ secondVariant α := by
  rw [secondVariant_eq hα0 hα1]
  apply div_nonneg _ hα0.le
  have h1 : (3 / 2 : ℝ) ^ α ≤ α * (3 / 2) + (1 - α) :=
    rpow_le_weighted_linear (by norm_num) hα0 hα1
  have h2 : (1 / 2 : ℝ) ^ α ≤ α * (1 / 2) + (1 - α) :=
    rpow_le_weighted_linear (by norm_num) hα0 hα1
  have hsum : (3 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α ≤ 2 := by linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hmul : (3 : ℝ) ^ α + 1 ≤ (2 : ℝ) ^ (α + 1) := by
    have heq : ((3 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α) * (2 : ℝ) ^ α = (3 : ℝ) ^ α + 1 := by
      rw [add_mul, ← Real.mul_rpow (by norm_num) (by norm_num),
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hpow : (2 : ℝ) * (2 : ℝ) ^ α = (2 : ℝ) ^ (α + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    have hle := mul_le_mul_of_nonneg_right hsum h2pos.le
    rw [heq, hpow] at hle
    exact hle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hmul
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

/-- Theorem 6 unboundedness of the first variant: for every blocklength `n` and real threshold `M`,
there exists `α ∈ (0, 1)` with `M < firstVariant n α`. -/
theorem firstVariant_unbounded (n : ℕ) (M : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ M < firstVariant n α := by
  let k : ℝ := max M 0 + 2
  have hk : 2 ≤ k := by
    dsimp [k]
    linarith [le_max_right M 0]
  refine ⟨1 / k, by positivity, ?_, ?_⟩
  · rw [div_lt_one (by linarith)]
    linarith
  · have hα0 : (0 : ℝ) < 1 / k := by positivity
    have hα1 : (1 / k : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    rw [firstVariant_eq n hα0]
    have hsec : 0 ≤ (n : ℝ) * secondVariant (1 / k) :=
      mul_nonneg (Nat.cast_nonneg n) (secondVariant_nonneg hα0 hα1)
    have hterm : (1 - 1 / k) / (1 / k) = k - 1 := by
      field_simp [show k ≠ 0 by linarith]
    rw [hterm]
    have hM : M ≤ max M 0 := le_max_left M 0
    dsimp [k] at *
    linarith

end QatlibQuantumEntanglement.Papers.ExpDistill26
