module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entanglement-polytope entropy, gamma scaling and distillation precision

ArXiv:1706.05019v3, Eqs. (4)–(7) and the final precision estimate. The Bernoulli distributional
limit is deliberately not asserted here: the fixed source defers its rigorous proof. The purity
threshold is proved as an equivalence for `L≥1` and `p≥1/2`.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.EntPolytopes17

/-- Purity of a qubit whose computational-basis population imbalance is `2z`. -/
noncomputable def qubitPurity (z : ℝ) : ℝ := 1 / 2 + 2 * z ^ 2

/-- One-qubit linear entropy. -/
noncomputable def qubitLinearEntropy (z : ℝ) : ℝ := 1 - qubitPurity z

theorem qubitLinearEntropy_eq (z : ℝ) : qubitLinearEntropy z = 1 / 2 - 2 * z ^ 2 := by
  unfold qubitLinearEntropy qubitPurity
  ring

/-- Mean linear entropy expressed through the squared norm of the critical local spectrum. -/
noncomputable def meanLinearEntropy (l normSq : ℝ) : ℝ := 1 / 2 - 2 / l * normSq

theorem meanLinearEntropy_antitone_normSq {l a b : ℝ} (hl : 0 < l) (h : a ≤ b) :
    meanLinearEntropy l b ≤ meanLinearEntropy l a := by
  unfold meanLinearEntropy
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / l by positivity)
  linarith

/-- The simplex determinant ratio and its rescaled version `d_C²`. -/
noncomputable def simplexDistanceSq (detG detMinor : ℝ) : ℝ := detG / detMinor

theorem rescaled_simplex_distance (detG detMinor : ℝ) :
    4 * simplexDistanceSq detG detMinor = 4 * detG / detMinor := by
  unfold simplexDistanceSq
  ring

/-- Rate conversion for `X/(4L)` when `X~Gamma(1/2,1/2)`. -/
theorem bartlett_scaled_rate {l : ℝ} (hl : l ≠ 0) :
    (1 / 2 : ℝ) / (1 / (4 * l)) = 2 * l := by
  field_simp
  ring

/-- Mean of the main gamma law `Gamma(1/2,2L)`. -/
theorem main_gamma_mean {l : ℝ} (hl : l ≠ 0) :
    (1 / 2 : ℝ) / (2 * l) = 1 / (4 * l) := by
  field_simp
  ring

/-- RMS distance scale associated with the gamma mean. -/
theorem rms_distance_scale {l : ℝ} (_hl : 0 < l) :
    Real.sqrt (1 / (4 * l)) = 1 / (2 * Real.sqrt l) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

/-- Local-spectrum precision from mixed-state purity. -/
noncomputable def precision (l p : ℝ) : ℝ := l / 2 * (1 - Real.sqrt (2 * p - 1))

/-- Exact purity threshold for generic large-`L` polytope witnessing. -/
noncomputable def purityThreshold (l : ℝ) : ℝ :=
  1 - 1 / (l * Real.sqrt l) + 1 / (2 * l ^ 3)

/-- The precision condition is equivalent to the explicit purity threshold. -/
theorem precision_le_iff_purity {l p : ℝ} (hl : 1 ≤ l) (hp : 1 / 2 ≤ p) :
    precision l p ≤ 1 / (2 * Real.sqrt l) ↔ purityThreshold l ≤ p := by
  have hl0 : 0 < l := by linarith
  have hr0 : 0 < Real.sqrt l := Real.sqrt_pos.2 hl0
  have hr2 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl0.le
  have hr1 : 1 ≤ Real.sqrt l := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hl
  have hlr0 : 0 < l * Real.sqrt l := mul_pos hl0 hr0
  have hlr1 : 1 ≤ l * Real.sqrt l := by
    have h := mul_le_mul hl hr1 (by norm_num : (0 : ℝ) ≤ 1) hl0.le
    nlinarith
  have hqle : 1 / (l * Real.sqrt l) ≤ 1 := by
    apply (div_le_iff₀ hlr0).2
    nlinarith
  have hq0 : 0 < 1 / (l * Real.sqrt l) := by positivity
  have ha0 : 0 ≤ 1 - 1 / (l * Real.sqrt l) := by linarith
  have hp0 : 0 ≤ 2 * p - 1 := by linarith
  have hshift : precision l p ≤ 1 / (2 * Real.sqrt l) ↔
      1 - 1 / (l * Real.sqrt l) ≤ Real.sqrt (2 * p - 1) := by
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * Real.sqrt l by positivity)
      have hs : l * Real.sqrt l * (1 - Real.sqrt (2 * p - 1)) ≤ 1 := by
        calc
          l * Real.sqrt l * (1 - Real.sqrt (2 * p - 1)) =
              (l / 2 * (1 - Real.sqrt (2 * p - 1))) * (2 * Real.sqrt l) := by
            field_simp
          _ ≤ (1 / (2 * Real.sqrt l)) * (2 * Real.sqrt l) := hm
          _ = 1 := by field_simp
      have hq : 1 - Real.sqrt (2 * p - 1) ≤ 1 / (l * Real.sqrt l) := by
        apply (le_div_iff₀ hlr0).2
        nlinarith
      linarith
    · intro h
      have hq : 1 - Real.sqrt (2 * p - 1) ≤ 1 / (l * Real.sqrt l) := by linarith
      have hs0 := (le_div_iff₀ hlr0).1 hq
      have hs : l * Real.sqrt l * (1 - Real.sqrt (2 * p - 1)) ≤ 1 := by
        nlinarith
      unfold precision
      rw [show 1 / (2 * Real.sqrt l) = (1 / 2) / Real.sqrt l by ring]
      apply (le_div_iff₀ hr0).2
      nlinarith
  rw [hshift]
  unfold purityThreshold
  rw [Real.le_sqrt ha0 hp0]
  have hq2 : (1 / (l * Real.sqrt l)) ^ 2 = 1 / l ^ 3 := by
    rw [div_pow]
    have hden : (l * Real.sqrt l) ^ 2 = l ^ 3 := by
      nlinarith [hr2]
    rw [hden, one_pow]
  have hq2half : 1 / (2 * l ^ 3) = (1 / (l * Real.sqrt l)) ^ 2 / 2 := by
    rw [hq2]
    ring
  rw [hq2half]
  constructor <;> intro h <;> nlinarith

theorem precision_at_maximally_mixed (l : ℝ) : precision l (1 / 2) = l / 2 := by
  unfold precision
  norm_num

theorem precision_at_pure (l : ℝ) : precision l 1 = 0 := by
  unfold precision
  norm_num

end QatlibQuantumEntanglement.Papers.EntPolytopes17
