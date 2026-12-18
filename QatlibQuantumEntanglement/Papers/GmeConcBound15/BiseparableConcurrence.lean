module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tripartite GME concurrence bound at `N = 3`: the exact biseparable threshold

ArXiv:1512.08845v1, Eq. (1), the odd-`N` branch of (3) at `N = 3`, Remark 1 and the closing summary.
By (1) a pure state with reduction-purity sum `s = Σ_α Tr ρ_α²` has `C₃ = 2^{−1/2}√(6 − s)`. The
biseparable state `|Φ⁺_d⟩ ⊗ |0⟩` has `s = 2 + 4/d` and `C₃ = √(2 − 2/d)`. The bound printed in (3)
for `N = 3` reads `2^{−1/2}√(2³ − 4 + 2/d − 2·C(3,1)/d)` and evaluates to the same `√(2 − 2/d)`,
which is `1` at `d = 2` exactly as Remark 1 states. Every pure biseparable state has
`s = 2 + 2(Tr ρ_A² + Tr ρ_B²) ≥ 2 + 4/d`, so the threshold is exact, and the GHZ state
`s = 3/d + 3/d²` exceeds the criterion for every `d ≥ 2`. The mixed-state convex roof and the
bipartite-concurrence lower bound (6) remain open.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.GmeConcBound15

/-- Eq. (1) at `N = 3`: `C₃(|ψ⟩) = 2^{−1/2}√(2³ − 2 − Σ_α Tr ρ_α²)`. -/
noncomputable def c3 (s : ℝ) : ℝ := (1 / Real.sqrt 2) * Real.sqrt (6 - s)

/-- For the biseparable state `|Φ⁺_d⟩ ⊗ |0⟩` the six reduced states give `Σ_α Tr ρ_α² = 4/d + 2`. -/
noncomputable def biseparableSum (d : ℝ) : ℝ := 4 / d + 2

/-- `C₃(|Φ⁺_d⟩⊗|0⟩) = √(2 − 2/d)`, the threshold stated in the paper's summary. -/
theorem c3_biseparable_eq (d : ℝ) (_hd : 0 < d) : c3 (biseparableSum d) = Real.sqrt (2 - 2 / d) := by
  unfold c3 biseparableSum
  rw [show 6 - (4 / d + 2) = 2 * (2 - 2 / d) by ring, Real.sqrt_mul (by norm_num),
    ← mul_assoc, one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.2 (by norm_num))), one_mul]

theorem c3_nonneg (d : ℝ) (hd : 0 < d) : 0 ≤ c3 (biseparableSum d) := by
  rw [c3_biseparable_eq d hd]
  exact Real.sqrt_nonneg _

/-- The odd-`N` bound printed in (3), specialised to `N = 3` with `C(3,1) = 3`:
`2^{1−N/2}√(2^N − 4 + 2/d − 2 Σ_{k=1}^{(N−1)/2} C(N,k)/d_k)`. -/
noncomputable def printedBoundN3 (d : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Real.sqrt (2 ^ 3 - 4 + 2 / d - 2 * (3 / d))

/-- For `N = 3` the printed bound is `2^{−1/2}√(4 − 4/d)`. -/
theorem printedBoundN3_eq (d : ℝ) :
    printedBoundN3 d = (1 / Real.sqrt 2) * Real.sqrt (4 - 4 / d) := by
  unfold printedBoundN3
  rw [show 2 ^ 3 - 4 + 2 / d - 2 * (3 / d) = 4 - 4 / d by ring]

theorem four_div_le_two {d : ℝ} (hd : 2 ≤ d) : 4 / d ≤ 2 := by
  have hd0 : 0 < d := by linarith
  exact (div_le_iff₀ hd0).2 (by linarith)

theorem printedBoundN3_nonneg {d : ℝ} (hd : 2 ≤ d) : 0 ≤ printedBoundN3 d := by
  rw [printedBoundN3_eq]
  have h : 0 ≤ 4 - 4 / d := by
    have h4 := four_div_le_two hd
    linarith
  exact mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) (Real.sqrt_nonneg _)

/-- The bound printed in (3) for `N = 3` equals the concurrence of the biseparable state
`|Φ⁺_d⟩ ⊗ |0⟩` for every dimension: the threshold `√(2 − 2/d)` is exact. -/
theorem printedBound_eq_biseparable (d : ℝ) (hd : 0 < d) :
    printedBoundN3 d = c3 (biseparableSum d) := by
  rw [printedBoundN3_eq, c3_biseparable_eq d hd]
  rw [show 4 - 4 / d = 2 * (2 - 2 / d) by ring, Real.sqrt_mul (by norm_num),
    ← mul_assoc, one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.2 (by norm_num))), one_mul]

/-- Remark 1: for `N = 3`, `d = 2` and `|ψ⟩ = |Φ⁺⟩ ⊗ |0⟩` the concurrence `C₃` is `1`. -/
theorem remarkOne_c3 : c3 (biseparableSum 2) = 1 := by
  rw [c3_biseparable_eq 2 (by norm_num)]
  norm_num

/-- Remark 1: the bound (3) at `N = 3`, `d = 2` is `1`, so the bound is tight there. -/
theorem remarkOne_bound : printedBoundN3 2 = 1 := by
  rw [printedBound_eq_biseparable 2 (by norm_num), remarkOne_c3]

/-- For a pure biseparable state `|φ⟩_{AB} ⊗ |χ⟩_C` the purity sum is `2 + 2(Tr ρ_A² + Tr ρ_B²)`;
with `Tr ρ_A², Tr ρ_B² ≥ 1/d` it is at least the biseparable-state value `2 + 4/d`. -/
theorem biseparableSum_minimal (a b d : ℝ) (ha : 1 / d ≤ a) (hb : 1 / d ≤ b) :
    biseparableSum d ≤ 2 + 2 * (a + b) := by
  have h2 : 1 / d + 1 / d ≤ a + b := add_le_add ha hb
  have h4 : 4 / d = 2 * (1 / d + 1 / d) := by ring
  unfold biseparableSum
  rw [h4]
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

/-- Hence the concurrence of every pure biseparable state is at most the printed bound, as the
main theorem requires. -/
theorem c3_biseparable_le_bound (a b d : ℝ) (hd : 0 < d) (ha : 1 / d ≤ a) (hb : 1 / d ≤ b) :
    c3 (2 + 2 * (a + b)) ≤ printedBoundN3 d := by
  rw [printedBound_eq_biseparable d hd]
  unfold c3
  have hle : 6 - (2 + 2 * (a + b)) ≤ 6 - biseparableSum d := by
    have h := biseparableSum_minimal a b d ha hb
    linarith
  have hsq := Real.sqrt_le_sqrt hle
  have hmul : (1 / Real.sqrt 2) * Real.sqrt (6 - (2 + 2 * (a + b))) ≤
      (1 / Real.sqrt 2) * Real.sqrt (6 - biseparableSum d) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  exact hmul

/-- Reduction-purity sum of the three-`d`-level GHZ state: the three one-party reductions are
`1/d` and the three two-party reductions are `1/d²`. -/
noncomputable def ghzSum (d : ℝ) : ℝ := 3 / d + 3 / d ^ 2

/-- The GHZ state is detected by the criterion for every `d ≥ 2`:
`4 − 4/d < 6 − 3/d − 3/d²`, since `(2d + 3)(d − 1) = 2d² + d − 3 > 0`. -/
theorem ghz_exceeds_bound {d : ℝ} (hd : 2 ≤ d) : printedBoundN3 d < c3 (ghzSum d) := by
  have hd0 : 0 < d := by linarith
  have hprod : 0 < (2 * d + 3) * (d - 1) := mul_pos (by linarith) (by linarith)
  have hdiv : 0 < (2 * d + 3) * (d - 1) / d ^ 2 := div_pos hprod (sq_pos_of_pos hd0)
  have hid : (2 * d + 3) * (d - 1) / d ^ 2 = 2 + 1 / d - 3 / d ^ 2 := by
    field_simp [ne_of_gt hd0]
    ring
  rw [hid] at hdiv
  have hleft : 0 ≤ 4 - 4 / d := by
    have h4 := four_div_le_two hd
    linarith
  have hinside : 4 - 4 / d < 6 - (3 / d + 3 / d ^ 2) := by
    have e1 : 4 / d = 4 * (1 / d) := by ring
    have e2 : 3 / d = 3 * (1 / d) := by ring
    have e3 : 3 / d ^ 2 = 3 * (1 / d) ^ 2 := by ring
    rw [e3] at hdiv
    rw [e1, e2, e3]
    linarith
  have hsq := Real.sqrt_lt_sqrt hleft hinside
  unfold c3
  have hmul : (1 / Real.sqrt 2) * Real.sqrt (4 - 4 / d) <
      (1 / Real.sqrt 2) * Real.sqrt (6 - ghzSum d) :=
    mul_lt_mul_of_pos_left hsq (by positivity)
  rw [printedBoundN3_eq]
  exact hmul

end QatlibQuantumEntanglement.Papers.GmeConcBound15
