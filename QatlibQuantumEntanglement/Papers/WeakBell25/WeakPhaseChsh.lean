module

public import QatlibQuantumEntanglement.Papers.CausalChsh25.ChshGameBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The phase-visibility CHSH bound

Singh and Kumar, arXiv:2512.22229v1, Eqs. (2.56)–(2.61).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WeakBell25

open Real Filter Topology
open QatlibQuantumEntanglement.Papers.CausalChsh25

/-- Visibility after applying the Gaussian phase-locking multiplier to
the local phase coefficient. -/
noncomputable def visibility (κ σ : ℝ) : ℝ := κ * exp (-2 * σ ^ 2)

/-- The continuous-record correlator in the stated analytic phase model. -/
noncomputable def correlation (V a b : ℝ) : ℝ := V * cos (2 * (a - b))

/-- The chosen convention for the four signed correlations. -/
noncomputable def score (V a a' b b' : ℝ) : ℝ :=
  correlation V a b + correlation V a b' + correlation V a' b - correlation V a' b'

private noncomputable def direction (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![cos (2*a), sin (2*a)]

private theorem norm_direction (a : ℝ) : ‖direction a‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [direction, Fin.sum_univ_two]

private theorem inner_direction (a b : ℝ) :
    inner ℝ (direction a) (direction b) = cos (2 * (a - b)) := by
  rw [show 2 * (a - b) = 2*a - 2*b by ring, cos_sub]
  simp [direction, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    mul_comm]

/-- The unit-circle model bounds the CHSH expression for all real
settings and every nonnegative visibility. -/
theorem score_abs_le (V a a' b b' : ℝ) (hV : 0 ≤ V) :
    |score V a a' b b'| ≤ 2 * sqrt 2 * V := by
  have h := vector_tsirelson_bound (direction a) (direction a') (direction b) (direction b')
    (norm_direction a) (norm_direction a') (norm_direction b) (norm_direction b')
  rw [inner_add_right, inner_sub_right, inner_direction, inner_direction,
    inner_direction, inner_direction] at h
  unfold score correlation
  rw [show V * cos (2*(a-b)) + V * cos (2*(a-b')) + V * cos (2*(a'-b)) -
      V * cos (2*(a'-b')) = V * (cos (2*(a-b)) + cos (2*(a-b')) +
      (cos (2*(a'-b)) - cos (2*(a'-b')))) by ring, abs_mul, abs_of_nonneg hV, mul_comm]
  exact mul_le_mul_of_nonneg_right h hV

/-- The standard equally spaced settings attain the scaled bound. -/
theorem score_attained (V : ℝ) :
    score V 0 (π / 4) (π / 8) (-(π / 8)) = 2 * sqrt 2 * V := by
  unfold score correlation
  have h₁ : 2 * (0 - π/8) = -(π/4) := by ring
  have h₂ : 2 * (0 - -(π/8)) = π/4 := by ring
  have h₃ : 2 * (π/4 - π/8) = π/4 := by ring
  have h₄ : 2 * (π/4 - -(π/8)) = π-π/4 := by ring
  rw [h₁, h₂, h₃, h₄, cos_neg, cos_pi_sub, cos_pi_div_four]
  ring

/-- A nonnegative Gaussian visibility admits a CHSH violation precisely
when it exceeds 1/√2. -/
theorem violation_iff (κ σ : ℝ) (hκ : 0 ≤ κ) :
    (∃ a a' b b', 2 < |score (visibility κ σ) a a' b b'|) ↔
      1 / sqrt 2 < visibility κ σ := by
  let V := visibility κ σ
  have hV : 0 ≤ V := mul_nonneg hκ (exp_pos _).le
  change (∃ a a' b b', 2 < |score V a a' b b'|) ↔ 1 / sqrt 2 < V
  rw [div_lt_iff₀ (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  constructor
  · rintro ⟨a, a', b, b', h⟩
    linarith [score_abs_le V a a' b b' hV]
  · intro h
    refine ⟨0, π/4, π/8, -(π/8), ?_⟩
    rw [score_attained, abs_of_nonneg (mul_nonneg (by positivity) hV)]
    linarith

/-- At perfect locking the phase coefficient is the whole visibility. -/
theorem visibility_zero (κ : ℝ) : visibility κ 0 = κ := by simp [visibility]

/-- The modeled visibility tends to zero as the locking width grows. -/
theorem visibility_tendsto (κ : ℝ) : Tendsto (visibility κ) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun σ : ℝ => σ ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hscale : Tendsto (fun σ : ℝ => 2 * σ ^ 2) atTop atTop :=
    h₂.const_mul_atTop (by norm_num)
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale)
  have he (σ : ℝ) : -(2 * σ ^ 2) = -2 * σ ^ 2 := by ring
  change Tendsto (fun σ : ℝ => κ * exp (-2 * σ ^ 2)) atTop (𝓝 0)
  simpa only [Function.comp_def, he, mul_zero] using h.const_mul κ

end QatlibQuantumEntanglement.Papers.WeakBell25
