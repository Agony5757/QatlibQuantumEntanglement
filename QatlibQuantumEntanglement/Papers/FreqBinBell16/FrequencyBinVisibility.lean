module

public import QatlibQuantumEntanglement.Papers.OpticDisord25.CoincidenceCorrelations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The time-resolved coincidence fringe and CHSH visibility

Guo, Mei, and Du, arXiv:1609.02282v2, Eqs. (2), (4)–(9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FreqBinBell16

open Real
open QatlibQuantumEntanglement.Papers.OpticDisord25

/-- The coincidence rate with the outcome product encoded as a real sign. -/
noncomputable def counts (G N k phase s : ℝ) : ℝ :=
  k * ((G - N) / 2 * (1 + s * cos phase) + N)

/-- The accidentals normalize the ideal coincidence fringe. -/
noncomputable def visibility (G N : ℝ) : ℝ := (G - N) / (G + N)

/-- The two-detector alternative has exactly the same visibility as the
four-detector expression at a fixed delay. -/
theorem twoDetector_eq (G N k phase : ℝ) (hk : k ≠ 0) (hGN : G + N ≠ 0) :
    (counts G N k phase 1 - counts G N k (phase + π) 1) /
      (counts G N k phase 1 + counts G N k (phase + π) 1) =
        visibility G N * cos phase := by
  unfold counts visibility
  rw [cos_add_pi]
  have hsum :
      k * ((G - N) / 2 * (1 + 1 * cos phase) + N) +
      k * ((G - N) / 2 * (1 + 1 * -cos phase) + N) = k * (G + N) := by ring
  rw [hsum]
  field_simp
  ring

/-- The four rates in Eq. (6) give the phase fringe in Eq. (4)
independently of the common acquisition factor. -/
theorem fourDetector_eq (G N k phase : ℝ) (hk : 0 < k) (hGN : G + N ≠ 0) :
    OpticDisord25.correlation (counts G N k phase 1) (counts G N k phase (-1))
      (counts G N k phase (-1)) (counts G N k phase 1) =
        visibility G N * cos phase := by
  unfold counts
  rw [correlation_scale _ _ _ _ _ hk]
  unfold OpticDisord25.correlation visibility
  have hden :
      (G - N) / 2 * (1 + 1 * cos phase) + N +
      ((G - N) / 2 * (1 + (-1) * cos phase) + N) +
      ((G - N) / 2 * (1 + (-1) * cos phase) + N) +
      ((G - N) / 2 * (1 + 1 * cos phase) + N) = 2 * (G + N) := by ring
  rw [hden]
  field_simp
  ring

/-- The scalar source score at a fixed delay and phase origin with both
primed phases shifted by minus π/2. -/
noncomputable def shiftedScore (V phase : ℝ) : ℝ :=
  V * cos phase - V * cos (phase - π/2) + V * cos (phase + π/2) + V * cos phase

/-- The time-dependent phase expression of the source's Eq. (9). -/
theorem shiftedScore_eq (V phase : ℝ) :
    shiftedScore V phase = 2 * V * (cos phase - sin phase) := by
  unfold shiftedScore
  rw [cos_sub, cos_add]
  norm_num
  ring

/-- A phase of minus π/4 yields the positive envelope value. -/
theorem shiftedScore_attained (V : ℝ) :
    shiftedScore V (-(π/4)) = 2 * sqrt 2 * V := by
  rw [shiftedScore_eq, cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]
  ring

/-- The entire real-delay fringe is bounded in magnitude by the
attainable envelope for nonnegative visibility. -/
theorem shiftedScore_abs_le (V phase : ℝ) (hV : 0 ≤ V) :
    |shiftedScore V phase| ≤ 2 * sqrt 2 * V := by
  have hnorm : |cos phase - sin phase| ≤ sqrt 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sin_sq_add_cos_sq phase, sq_nonneg (cos phase + sin phase)]
  rw [shiftedScore_eq, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hV)]
  have h := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV)
  convert h using 1
  ring

end QatlibQuantumEntanglement.Papers.FreqBinBell16
