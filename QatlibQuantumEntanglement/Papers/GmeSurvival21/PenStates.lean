module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair-entangled network states: thresholds, witnesses and asymptotic bounds

ArXiv:2106.04634v2, Table I, Propositions 1–4, Theorems 1–4 and Lemmas 1–2. The tripartite
PEN thresholds of Table I are reproduced from the witness expectations (12) and (16); the
cubic (16) is factored through its root `(2√5−3)/3`. The biseparability bound (17) of
Proposition 3 is the root of the quadratic that makes the two separability constraints on
the free parameter `q` compatible, and it reduces to the Table I value at `d = 2`, as does
`3/(3+2d)` for Proposition 4. Theorem 1 gives the star bound `n ≥ (1+p)/(1−p)`; the interval
(6) of Theorem 3 is non-empty for every `d ≥ 2`; Lemma 1 uses that each bipartition of `n`
parties is crossed by at least `n−1` pairs. The operator-level decompositions, the
distillation protocol behind `p₀ ≃ 0.865` and the nonlocality parts remain open.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.GmeSurvival21

/-- Table I bound for biseparability of the 2-qubit star PEN state. -/
noncomputable def starBisep : ℝ := (1 + 2 * Real.sqrt 2) / 7

/-- Table I bound for GME of the 2-qubit star PEN state. -/
noncomputable def starGme : ℝ := 1 / Real.sqrt 3

/-- Table I bound for biseparability of the 2-qubit triangle PEN state. -/
noncomputable def ccBisep : ℝ := 3 / 7

/-- Table I bound for GME of the 2-qubit triangle PEN state. -/
noncomputable def ccGme : ℝ := (2 * Real.sqrt 5 - 3) / 3

/-- Expectation `tr(W σstar(p))` of the witness (7): `(3/2)(1 − 3p²)`. -/
noncomputable def starWitnessValue (p : ℝ) : ℝ := (3 / 2) * (1 - 3 * p ^ 2)

/-- Expectation `tr(W σcc(p))` of the witness (13): `(3/64)(11 + 15p − 63p² − 27p³)`. -/
noncomputable def ccWitnessValue (p : ℝ) : ℝ := (3 / 64) * (11 + 15 * p - 63 * p ^ 2 - 27 * p ^ 3)

/-- The witness (7) detects GME exactly above `p = 1/√3` (Proposition 1). -/
theorem starWitness_negative_iff (p : ℝ) (hp : 0 ≤ p) :
    starWitnessValue p < 0 ↔ 1 < Real.sqrt 3 * p := by
  unfold starWitnessValue
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show 0 ≤ 3 by norm_num)
  have hsp : 0 ≤ Real.sqrt 3 * p := mul_nonneg hs.le hp
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hprod := mul_nonneg (sub_nonneg.mpr hcon) hsp
    nlinarith
  · intro h
    have hprod : 0 < (Real.sqrt 3 * p - 1) * (Real.sqrt 3 * p + 1) :=
      mul_pos (sub_pos.mpr h) (by linarith)
    nlinarith

/-- The cubic of (16) factors through its root:
`27p³ + 63p² − 15p − 11 = (3p + 3 − 2√5)(9p² + (12+6√5)p + 3 + 2√5)`. -/
theorem ccCubic_factor (p : ℝ) :
    27 * p ^ 3 + 63 * p ^ 2 - 15 * p - 11 =
      (3 * p + 3 - 2 * Real.sqrt 5) * (9 * p ^ 2 + (12 + 6 * Real.sqrt 5) * p + 3 + 2 * Real.sqrt 5) := by
  have h := Real.sq_sqrt (show 0 ≤ 5 by norm_num)
  ring_nf
  rw [h]
  ring

/-- The quadratic factor of the cubic (16) is positive. -/
theorem ccCubic_quadratic_pos (p : ℝ) (hp : 0 ≤ p) :
    0 < 9 * p ^ 2 + (12 + 6 * Real.sqrt 5) * p + 3 + 2 * Real.sqrt 5 := by
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-- The witness (13) detects GME exactly above `p = (2√5−3)/3` (Proposition 2). -/
theorem ccWitness_negative_iff (p : ℝ) (hp : 0 ≤ p) : ccWitnessValue p < 0 ↔ ccGme < p := by
  unfold ccWitnessValue ccGme
  have hq := ccCubic_quadratic_pos p hp
  have hf := ccCubic_factor p
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hnonneg : 0 ≤ (2 * Real.sqrt 5 - 3 - 3 * p) *
        (9 * p ^ 2 + (12 + 6 * Real.sqrt 5) * p + 3 + 2 * Real.sqrt 5) := by
      apply mul_nonneg _ hq.le
      rw [sub_nonneg]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)] at hcon
      linarith
    nlinarith
  · intro h
    have hpos : 0 < (3 * p + 3 - 2 * Real.sqrt 5) *
        (9 * p ^ 2 + (12 + 6 * Real.sqrt 5) * p + 3 + 2 * Real.sqrt 5) := by
      apply mul_pos _ hq
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)] at h
      nlinarith
    nlinarith

theorem sqrt2_bounds : 14142 / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

theorem sqrt3_bounds : 17320 / 10000 < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

theorem sqrt5_bounds : 2236067 / 1000000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2236068 / 1000000 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num

/-- Numerical values of the Table I bounds (printed to three decimals: 0.429, 0.491, 0.547, 0.577). -/
theorem table_values :
    4285 / 10000 < ccBisep ∧ ccBisep < 4286 / 10000 ∧
      4907 / 10000 < ccGme ∧ ccGme < 4908 / 10000 ∧
      5469 / 10000 < starBisep ∧ starBisep < 5470 / 10000 ∧
      5773 / 10000 < starGme ∧ starGme < 5774 / 10000 := by
  unfold ccBisep ccGme starBisep starGme
  have h2 := sqrt2_bounds
  have h3 := sqrt3_bounds
  have h5 := sqrt5_bounds
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 10000)]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10000) (by norm_num : (0 : ℝ) < 7)]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 10000)]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10000) (Real.sqrt_pos.2 (by norm_num))]
    nlinarith
  · rw [div_lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num : (0 : ℝ) < 10000)]
    nlinarith

/-- Ordering of the Table I bounds: all bounds lie above the entanglement threshold `1/3` of
the isotropic edges, and connectivity helps. -/
theorem table_order :
    1 / 3 < ccBisep ∧ ccBisep < ccGme ∧ ccGme < starBisep ∧ starBisep < starGme ∧ starGme < 1 := by
  unfold ccBisep ccGme starBisep starGme
  have h2 := sqrt2_bounds
  have h3 := sqrt3_bounds
  have h5 := sqrt5_bounds
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 7)]
    nlinarith
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [mul_nonneg (show 0 ≤ 17321 / 10000 - Real.sqrt 3 by linarith [h3.2])
      (show 0 ≤ 1 + 2 * Real.sqrt 2 by positivity)]
  · rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith

/-- There is a non-empty window `(ccGme, starBisep]` in which the triangle state is GME while
the star state is biseparable. -/
theorem connectivity_window_nonempty : ccGme < starBisep := table_order.2.2.1

/-- Biseparability bound (17) of Proposition 3 for `d`-dimensional star edges. -/
noncomputable def starBisepDim (d : ℝ) : ℝ := ((1 + Real.sqrt 2) * d - 1) / (d ^ 2 + 2 * d - 1)

/-- The bound (17) is the positive root of `p²(d²+2d−1) + p(2−2d) − 1 = 0`. -/
theorem starBisepDim_isRoot (d : ℝ) (hd : 1 < d) :
    starBisepDim d ^ 2 * (d ^ 2 + 2 * d - 1) + starBisepDim d * (2 - 2 * d) - 1 = 0 := by
  unfold starBisepDim
  have h := Real.sq_sqrt (show 0 ≤ 2 by norm_num)
  have hd0 : 0 < d ^ 2 + 2 * d - 1 := by nlinarith
  have hd0ne : (d ^ 2 + 2 * d - 1) ≠ 0 := ne_of_gt hd0
  field_simp [hd0ne]
  ring_nf
  rw [h]
  have hd0' : -1 + 2 * d + d ^ 2 ≠ 0 := by nlinarith
  simp only [inv_eq_one_div]
  field_simp [hd0']
  ring

/-- Compatibility of the two separability constraints (22) and (25) on the free parameter `q`
is equivalent to the quadratic inequality solved by (17). -/
theorem prop3_compat_iff (p d : ℝ) (hp : 0 < p) (hd : 0 < d) :
    1 - (1 - p) ^ 2 / (p ^ 2 * d ^ 2) ≤ (2 - 2 * p) / (p * d) ↔
      p ^ 2 * (d ^ 2 + 2 * d - 1) + p * (2 - 2 * d) - 1 ≤ 0 := by
  have hp2 : 0 < p ^ 2 * d ^ 2 := mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hd)
  have hpd : 0 < p * d := mul_pos hp hd
  constructor <;> intro h
  · field_simp at h
    nlinarith
  · field_simp
    nlinarith

/-- At `d = 2` the bound (17) is the Table I value `(1+2√2)/7`. -/
theorem starBisepDim_two : starBisepDim 2 = starBisep := by
  unfold starBisepDim starBisep
  ring

/-- At `d = 2` the bound of Proposition 4 is the Table I value `3/7`. -/
theorem ccBisepDim_two : (3 : ℝ) / (3 + 2 * 2) = ccBisep := by
  unfold ccBisep
  norm_num

/-- Theorem 1 for the 2-qubit star: `n − 1 ≥ 2p/(1−p)` is `p(n+1) ≥ n − 1` for `p < 1`. -/
theorem star_tree_bound_iff (n p : ℝ) (hp1 : p < 1) :
    n - 1 ≥ 2 * p / (1 - p) ↔ p * (n + 1) ≤ n - 1 := by
  rw [ge_iff_le, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - p)]
  constructor <;> intro h <;> nlinarith

/-- The printed illustration of Theorem 1: `p = 0.6` gives `n ≥ 4` and `p = 0.95` gives `n ≥ 39`. -/
theorem star_bound_p06 : (1 + 3 / 5) / (1 - 3 / 5) = (4 : ℝ) := by norm_num

theorem star_bound_p095 : (1 + 19 / 20) / (1 - 19 / 20) = (39 : ℝ) := by norm_num

/-- At `p = 3/5` the star is biseparable for `n ≥ 4`, i.e. beyond three parties. -/
theorem star_p06_four_parties : (3 / 5 : ℝ) * (4 + 1) ≤ 4 - 1 := by norm_num

/-- At `p = 19/20` the star is biseparable for `n ≥ 39`, bounding the size to 38 parties. -/
theorem star_p095_thirty_nine : (19 / 20 : ℝ) * (39 + 1) ≤ 39 - 1 := by norm_num

/-- Lemma 1: a bipartition of `n` parties into groups of sizes `k` and `n − k` is crossed by
`k(n−k)` pairs, which is at least `n − 1`. -/
theorem crossing_pairs_lower (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    n - 1 ≤ k * (n - k) := by
  have h1 : (k - 1) * 1 ≤ (k - 1) * (n - k) := Nat.mul_le_mul_left (k - 1) (by omega)
  have h2 : k * (n - k) = (k - 1) * (n - k) + (n - k) := by
    nth_rewrite 1 [← Nat.sub_add_cancel hk1]
    rw [add_mul, one_mul]
  rw [h2]
  rw [mul_one] at h1
  omega

/-- The average-fidelity bound (44): `2/(n(n−1)) [n(n−1)/2 − (n−1)/2] = 1 − 1/n`. -/
theorem lemma1_average (n : ℝ) (hn : 2 ≤ n) :
    2 / (n * (n - 1)) * (n * (n - 1) / 2 - (n - 1) / 2) = 1 - 1 / n := by
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  field_simp

/-- `(1 + 1/k)^k < 11/4` for every positive `k`, through `(1 + 1/k)^k ≤ e < 2.7182818286`. -/
theorem one_add_one_div_pow_lt (k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ k < 11 / 4 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp 1 := by
          congr 1
          field_simp
    _ < 2.7182818286 := Real.exp_one_lt_d9
    _ < 11 / 4 := by norm_num

/-- The interval (6) of Theorem 3 is non-empty for every `d ≥ 2`:
`(3d−1)(d−1)^(d−1) > d^d`. -/
theorem theorem3_ratio (d : ℕ) (hd : 2 ≤ d) :
    ((d : ℝ) - 1) ^ (d - 1) * (3 * (d : ℝ) - 1) > (d : ℝ) ^ d := by
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hD : (0 : ℝ) < (d : ℝ) := by linarith
  have hpow : (0 : ℝ) < ((d : ℝ) - 1) ^ (d - 1) := pow_pos hD1 _
  have hkey : ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) < 3 - 1 / (d : ℝ) := by
    rcases Nat.lt_or_ge d 4 with h | h
    · interval_cases d <;> norm_num
    · have hk := one_add_one_div_pow_lt (d - 1) (by omega)
      have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        ring
      rw [hcast] at hk
      have hq : 1 / (d : ℝ) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
        rw [div_le_iff₀ hD]
        nlinarith
      have hrw : (1 + 1 / ((d : ℝ) - 1)) = (d : ℝ) / ((d : ℝ) - 1) := by
        field_simp
        ring
      rw [hrw] at hk
      linarith
  have h2 : ((d : ℝ) - 1) ^ (d - 1) * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) <
      ((d : ℝ) - 1) ^ (d - 1) * (3 - 1 / (d : ℝ)) := mul_lt_mul_of_pos_left hkey hpow
  have h3 : ((d : ℝ) - 1) ^ (d - 1) * ((d : ℝ) / ((d : ℝ) - 1)) ^ (d - 1) = (d : ℝ) ^ (d - 1) := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (ne_of_gt hpow)]
    ring
  rw [h3] at h2
  have h4 : ((d : ℝ) - 1) ^ (d - 1) * (3 - 1 / (d : ℝ)) =
      ((d : ℝ) - 1) ^ (d - 1) * (3 * (d : ℝ) - 1) / (d : ℝ) := by
    field_simp
  rw [h4, lt_div_iff₀ hD] at h2
  have h5 : (d : ℝ) ^ (d - 1) * (d : ℝ) = (d : ℝ) ^ d := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h5] at h2
  exact h2

/-- The upper end of the interval (6) is the printed closed form, and at `d = 2` it is `5/12 > 1/3`. -/
theorem theorem3_upper_two :
    (3 * (2 : ℕ) - 1) * (2 - 1) ^ (2 - 1) / ((2 + 1) * (2 : ℝ) ^ 2) = 5 / 12 := by norm_num

theorem theorem3_interval_two :
    (1 : ℝ) / ((2 : ℕ) + 1) < (3 * 2 - 1) * (2 - 1) ^ (2 - 1) / ((2 + 1) * (2 : ℝ) ^ 2) := by
  norm_num

end QatlibQuantumEntanglement.Papers.GmeSurvival21
