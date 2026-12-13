module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import QatlibQuantumEntanglement.Papers.FullBloch25.FullBlochCorrelations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical and real-vector bounds for generalized CHSH

Valcarce, Zivy, Sangouard and Sekatski, arXiv:2011.03047v2, Eq. (2).
The coefficients `c` and `s` specialize to cosine and sine of the test angle.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GeneralChsh20

open scoped RealInnerProductSpace

/-- The weighted score as a function of the paper's two correlators. -/
noncomputable def score (c s X Y : ℝ) : ℝ := Real.sqrt 2 * (c * X + s * Y)

/-- The deterministic sign-strategy instance of (2). -/
noncomputable def strategyScore (c s : ℝ) (a₀ a₁ b₀ b₁ : Bool) : ℝ :=
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  score c s (sign a₀ * (sign b₀ + sign b₁)) (sign a₁ * (sign b₀ - sign b₁))

/-- Both possible deterministic sign relations on Bob's side give the
reported exact local upper bound. -/
theorem strategyScore_le (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (a₀ a₁ b₀ b₁ : Bool) :
    strategyScore c s a₀ a₁ b₀ b₁ ≤ 2 * Real.sqrt 2 * max c s := by
  have h (k : ℝ) (hk : k ≤ 2 * max c s) :
      Real.sqrt 2 * k ≤ 2 * Real.sqrt 2 * max c s := by
    calc
      _ ≤ Real.sqrt 2 * (2 * max c s) :=
        mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)
      _ = _ := by ring
  unfold strategyScore score
  apply h
  have h₁ := le_max_left c s
  have h₂ := le_max_right c s
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> norm_num <;> linarith

/-- A deterministic local strategy attains the larger nonnegative weight. -/
theorem strategyScore_attains (c s : ℝ) :
    ∃ a₀ a₁ b₀ b₁ : Bool, strategyScore c s a₀ a₁ b₀ b₁ = 2 * Real.sqrt 2 * max c s := by
  rcases le_total c s with h | h
  · refine ⟨true, true, true, false, ?_⟩
    simp [strategyScore, score, max_eq_right h]
    ring
  · refine ⟨true, true, true, true, ?_⟩
    simp [strategyScore, score, max_eq_left h]
    ring

/-- In the unit real-vector representation the two observed correlators
belong to the radius-two disk. -/
theorem vector_correlator_disk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a₀ a₁ b₀ b₁ : E) (ha₀ : ‖a₀‖ = 1) (ha₁ : ‖a₁‖ = 1)
    (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    ⟪a₀, b₀ + b₁⟫ ^ 2 + ⟪a₁, b₀ - b₁⟫ ^ 2 ≤ 4 := by
  have hp : |⟪a₀, b₀ + b₁⟫| ≤ ‖b₀ + b₁‖ := by
    simpa [ha₀] using abs_real_inner_le_norm a₀ (b₀ + b₁)
  have hm : |⟪a₁, b₀ - b₁⟫| ≤ ‖b₀ - b₁‖ := by
    simpa [ha₁] using abs_real_inner_le_norm a₁ (b₀ - b₁)
  have hsp := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hp
  have hsm := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hm
  rw [sq_abs, norm_add_sq_real, hb₀, hb₁] at hsp
  rw [sq_abs, norm_sub_sq_real, hb₀, hb₁] at hsm
  linarith

/-- A normalized direction on the correlator disk has the dimension-free
vector upper bound, with no assumption on the angle's quadrant. -/
theorem score_abs_le (c s X Y : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hxy : X ^ 2 + Y ^ 2 ≤ 4) :
    |score c s X Y| ≤ 2 * Real.sqrt 2 := by
  have hlag : (c * X + s * Y) ^ 2 + (c * Y - s * X) ^ 2 =
      (c ^ 2 + s ^ 2) * (X ^ 2 + Y ^ 2) := by ring
  rw [h, one_mul] at hlag
  have hs : (c * X + s * Y) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    nlinarith only [hlag, hxy, sq_nonneg (c * Y - s * X)]
  have hh : |c * X + s * Y| ≤ 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))).mp
    rwa [sq_abs]
  rw [score, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), mul_comm 2]
  exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)

/-- Planar Bloch directions on the even Bell state have the two required
correlators and attain the vector upper value. -/
theorem evenBell_score_attains (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    let a₀ : Fin 3 → ℝ := ![0, 0, 1]
    let a₁ : Fin 3 → ℝ := ![1, 0, 0]
    let b₀ : Fin 3 → ℝ := ![s, 0, c]
    let b₁ : Fin 3 → ℝ := ![-s, 0, c]
    (∑ i, b₀ i ^ 2) = 1 ∧ (∑ i, b₁ i ^ 2) = 1 ∧
    score c s
      (FullBloch25.correlation a₀ b₀ + FullBloch25.correlation a₀ b₁)
      (FullBloch25.correlation a₁ b₀ - FullBloch25.correlation a₁ b₁) = 2 * Real.sqrt 2 := by
  have hc : c * (2 * c) + s * (2 * s) = 2 := by nlinarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
    linarith only [h]
  · simp [Fin.sum_univ_three]
    linarith only [h]
  · norm_num [FullBloch25.correlation_eq, score]
    rw [← two_mul c, ← two_mul s, hc]
    ring

end QatlibQuantumEntanglement.Papers.GeneralChsh20
