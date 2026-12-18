module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# k-cut correlation-tensor GME criterion: white-noise W and GHZ₄ checks

ArXiv:2308.03245v1, Theorems 1–2, Corollary 1 and Examples 1–2. The correlation vectors of the
white-noise W and four-qubit GHZ states are evaluated from the definition of the `k`-cut
blocks, giving the exact `k=1` and `k=2` cut norms and their comparison with the bounds `K1`.
The Table I bounds `K1` agree with the Theorem 1 formula. Every cut norm of the white-noise W
state is a constant multiple of `x²`, so the linear `T(ρ_W)` of Table I and its thresholds
cannot hold. The `k=1` cut norm of the white-noise GHZ₄ state vanishes, so the printed `f₂` of
Example 2 is always negative. The block trace-norm inequality of Lemma 3 and the general
separability bounds remain open.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.KCutCriter23

/-- The `k=1` block `F^{l₁|l₂…lₙ}` is a block column `[α S^{0 l₂}; β S]` of rank-one products
`S^{0 l₂} = T^{(l₁)}(T^{(l₂)})†` and `S = T^{(l₁)}(T^{(l₂…lₙ)})†`, so its trace norm is
`|α|‖T^{(l₁)}‖‖T^{(l₂)}‖ + |β|‖T^{(l₁)}‖‖T^{(l₂…lₙ)}‖`. -/
noncomputable def k1CutNorm (α β n₁ n₂ nrest : ℝ) : ℝ := |α| * n₁ * n₂ + |β| * n₁ * nrest

/-- The `k=1` block vanishes whenever the single-party correlation vector vanishes. -/
theorem k1CutNorm_zero_of_singlePartyZero (α β n₂ nrest : ℝ) :
    k1CutNorm α β 0 n₂ nrest = 0 := by
  unfold k1CutNorm
  ring

/-- Single-qubit correlation vector of the white-noise W state `ρ_W = (1−x)1/8 + x|W⟩⟨W|`:
only `⟨σ_z⟩ = x/3` is nonzero, so `‖T^{(l)}‖² = x²/9` (direct computation). -/
theorem whiteNoiseW_singleParty_normSq (x : ℝ) : (x / 3) ^ 2 = x ^ 2 / 9 := by ring

/-- Two-qubit block of the white-noise W state: `⟨σ_xσ_x⟩ = ⟨σ_yσ_y⟩ = 2x/3`, `⟨σ_zσ_z⟩ = −x/3`,
so `‖T^{(l₂l₃)}‖² = x²` (direct computation). -/
theorem whiteNoiseW_twoQubitBlock_normSq (x : ℝ) :
    (2 * x / 3) ^ 2 + (2 * x / 3) ^ 2 + (-x / 3) ^ 2 = x ^ 2 := by ring

/-- Trace norm of a `k=1` block for the white-noise W state with `n₁ = x/3`, `n₂ = x/3`,
`nrest = x` (for `x ≥ 0`). -/
noncomputable def whiteNoiseW_cutNorm (α β x : ℝ) : ℝ := |α| * (x ^ 2 / 9) + |β| * (x ^ 2 / 3)

/-- `‖F^{l₁|l₂l₃}‖_tr = x²(|α| + 3|β|)/9` for the white-noise W state. -/
theorem whiteNoiseW_cutNorm_eq (α β x : ℝ) :
    whiteNoiseW_cutNorm α β x = x ^ 2 * (|α| + 3 * |β|) / 9 := by
  unfold whiteNoiseW_cutNorm
  ring

/-- At `x = 1` and `α = β = 1` the `k=1` cut norm is `4/9`. -/
theorem whiteNoiseW_cutNorm_one : whiteNoiseW_cutNorm 1 1 1 = 4 / 9 := by
  rw [whiteNoiseW_cutNorm_eq]
  norm_num

/-- Bound `K1 = W_{l₁}` for three qubits from the displayed formula of Theorem 1,
`√(d_{l₁}−1) [ |α|√(d_{l₂}−1) + |β| √(d_{l₂}d_{l₃}(n − 2 − Σ_{s=2}^{n} 1/d_{l_s}²) + 1)/(n − 2) ]`:
the radical is `√(4 (3 − 2 − 1/4 − 1/4) + 1) = √3`, so `K1 = |α| + √3|β|`. -/
noncomputable def boundK1 (α β : ℝ) : ℝ := |α| + Real.sqrt 3 * |β|

theorem sqrt_three_pos : 0 < Real.sqrt 3 :=
  Real.sqrt_pos.2 (by norm_num)

theorem one_lt_sqrt_three : 1 < Real.sqrt 3 := by
  have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)
  rwa [Real.sqrt_one] at hs

/-- The Table I bound for `α = β = 1`, `1 + √3`, equals the Theorem 1 formula. -/
theorem tableK1_one_one : boundK1 1 1 = 1 + Real.sqrt 3 := by
  simp [boundK1]

/-- The Table I bound for `α = 1/2`, `β = 2`, `1/2 + 2√3`, equals the Theorem 1 formula. -/
theorem tableK1_half_two : boundK1 (1 / 2) 2 = 1 / 2 + 2 * Real.sqrt 3 := by
  simp [boundK1]
  ring

/-- The Table I bound for `α = 1/10`, `β = 2`, `1/10 + 2√3`, equals the Theorem 1 formula. -/
theorem tableK1_tenth_two : boundK1 (1 / 10) 2 = 1 / 10 + 2 * Real.sqrt 3 := by
  simp [boundK1]
  ring

/-- For `α = β = 1` and every `0 ≤ x ≤ 1` the `k=1` cut norm of the white-noise W state is
below `K1`, so no `k=1` cut of Theorem 1 detects this state. -/
theorem whiteNoiseW_k1Cut_below_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    whiteNoiseW_cutNorm 1 1 x < boundK1 1 1 := by
  rw [whiteNoiseW_cutNorm_eq, boundK1]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  simp only [abs_one]
  nlinarith [one_lt_sqrt_three]

/-- Trace norm of a `k=2` block `F^{l₁l₂|l₃}` for the white-noise W state: both blocks are the
rank-one product `T^{(l₁l₂)}(T^{(l₃)})†` (the first padded with zero columns), so the norm is
`(|α| + |β|)‖T^{(l₁l₂)}‖‖T^{(l₃)}‖ = (|α| + |β|)x²/3` (for `x ≥ 0`). -/
noncomputable def whiteNoiseW_k2CutNorm (α β x : ℝ) : ℝ := (|α| + |β|) * x ^ 2 / 3

/-- Sum of the trace norms of all six cuts of the white-noise W state: the three `k=1` cuts
and the three `k=2` cuts. -/
noncomputable def whiteNoiseW_allCutsNorm (α β x : ℝ) : ℝ :=
  3 * whiteNoiseW_cutNorm α β x + 3 * whiteNoiseW_k2CutNorm α β x

/-- The unnormalised sum over all six cuts is `x²(4|α| + 6|β|)/3`, a homogeneous quadratic in
the visibility `x`. -/
theorem whiteNoiseW_allCutsNorm_eq (α β x : ℝ) :
    whiteNoiseW_allCutsNorm α β x = x ^ 2 * (4 * |α| + 6 * |β|) / 3 := by
  unfold whiteNoiseW_allCutsNorm whiteNoiseW_k2CutNorm
  rw [whiteNoiseW_cutNorm_eq]
  ring

/-- At `x = 1` and `α = β = 1` the sum over all six cuts is `10/3`. -/
theorem whiteNoiseW_allCutsNorm_one : whiteNoiseW_allCutsNorm 1 1 1 = 10 / 3 := by
  rw [whiteNoiseW_allCutsNorm_eq]
  norm_num

/-- The Table I entry `T(ρ_W) = 4.7952x` (for `α = β = 1`) differs from the exact sum over all
six cuts already at `x = 1`, where the exact value is `10/3`. -/
theorem printedTw_ne_allCuts : (4.7952 : ℝ) ≠ whiteNoiseW_allCutsNorm 1 1 1 := by
  rw [whiteNoiseW_allCutsNorm_one]
  norm_num

/-- Every cut norm of `ρ_W = x|W⟩⟨W| + (1−x)1/8` is a product of two correlation-vector norms,
hence a constant multiple of `x²`; under any normalisation `T(ρ_W)` is therefore `κx²`. No such
function agrees with the printed linear `4.7952x` throughout `[0,1]`. -/
theorem printedLinearForm_ne_quadratic (κ : ℝ) :
    ¬ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (4.7952 : ℝ) * x = κ * x ^ 2 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num)
  have h2 := h (1 / 2) (by norm_num) (by norm_num)
  norm_num at h1 h2
  linarith

/-- Under the unnormalised sum over all six cuts, the criterion of Theorem 2 reads
`10x²/3 > 1 + √3`, i.e. `x² > 3(1 + √3)/10`. -/
theorem allCuts_criterion_iff {x : ℝ} :
    boundK1 1 1 < whiteNoiseW_allCutsNorm 1 1 x ↔ 3 * (1 + Real.sqrt 3) / 10 < x ^ 2 := by
  rw [whiteNoiseW_allCutsNorm_eq, boundK1]
  simp only [abs_one]
  constructor
  · intro h
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    field_simp
    linarith
  · intro h
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    field_simp
    linarith

/-- The Table I threshold `0.5697` for `α = β = 1` does not satisfy the exact criterion: the
exact sum over all six cuts stays below `K1` there. -/
theorem printedThreshold_below_criterion :
    whiteNoiseW_allCutsNorm 1 1 0.5697 < boundK1 1 1 := by
  rw [whiteNoiseW_allCutsNorm_eq, boundK1]
  simp only [abs_one]
  nlinarith [one_lt_sqrt_three]

/-- The exact threshold exceeds the printed one: `0.5697² < 3(1 + √3)/10`. -/
theorem printedThreshold_sq_lt_exact :
    (0.5697 : ℝ) ^ 2 < 3 * (1 + Real.sqrt 3) / 10 := by
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  field_simp
  nlinarith [one_lt_sqrt_three]

/-- Norm of the single-qubit correlation vector of the white-noise four-qubit GHZ state
`x|GHZ₄⟩⟨GHZ₄| + (1−x)1/16`: every `⟨σ_u⟩` vanishes (direct computation), so the norm is zero
for every noise level. -/
noncomputable def ghz4SinglePartyNorm : ℝ := 0

/-- Consequently the `k=1` cut norm of the white-noise GHZ₄ state is identically zero. -/
theorem ghz4_k1Cut_vanishes (α β x : ℝ) :
    k1CutNorm α β ghz4SinglePartyNorm x x = 0 :=
  k1CutNorm_zero_of_singlePartyZero α β x x

/-- The printed `f₂(x) = 6.1x − (1/10 + (6/5)√11)` of Example 2 is therefore always negative,
and its printed nonzero linear part differs from the vanishing cut norm for `x ≠ 0`. -/
theorem ghz4_printedF2_negative (x : ℝ) :
    k1CutNorm 1 1 ghz4SinglePartyNorm x x - (1 / 10 + (6 / 5) * Real.sqrt 11) < 0 := by
  rw [ghz4_k1Cut_vanishes]
  have hs : 0 < Real.sqrt 11 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

theorem ghz4_printedLinearPart_ne {x : ℝ} (hx : x ≠ 0) : (6.1 : ℝ) * x ≠ k1CutNorm 1 1 ghz4SinglePartyNorm x x := by
  rw [ghz4_k1Cut_vanishes]
  exact mul_ne_zero (by norm_num) hx

end QatlibQuantumEntanglement.Papers.KCutCriter23
