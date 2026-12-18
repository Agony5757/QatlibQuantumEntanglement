module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bell-score to communication-success conversion

ArXiv:1209.2962v2, Eqs. (7)–(8) and (14)–(16). The coefficient count and
printed decimals are checked independently of the resource state's separability proof.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BoundComm12

/-- Communication success probability associated with a Bell value and absolute weight G. -/
noncomputable def successFromBell (value weight : ℝ) : ℝ := (1 + value / weight) / 2

/-- The success formula is strictly increasing in the Bell value for positive total weight. -/
theorem successFromBell_strict_mono {B S G : ℝ} (hG : 0 < G) (h : B < S) :
    successFromBell B G < successFromBell S G := by
  unfold successFromBell
  have hdiv : B / G < S / G := (div_lt_div_iff_of_pos_right hG).mpr h
  linarith

/-- The difference of success probabilities is the Bell-value gap over twice the total weight. -/
theorem successFromBell_sub (B S G : ℝ) (hG : G ≠ 0) :
    successFromBell S G - successFromBell B G = (S - B) / (2 * G) := by
  unfold successFromBell
  field_simp [hG]
  ring

/-- The homogenized H05 expression has total absolute coefficient weight 22. -/
theorem homogenized_absolute_weight : (5 + 3 + 6 + 3 + 1 + 3 + 1 : ℝ) = 22 := by
  norm_num

/-- The classical bound eight and total weight 22 give success probability 15/22. -/
theorem classical_score_exact : successFromBell 8 22 = 15 / 22 := by
  norm_num [successFromBell]

/-- The printed quantum Bell value gives its exact rational communication score. -/
theorem quantum_score_exact :
    successFromBell 8.00685 22 = 600137 / 880000 := by
  norm_num [successFromBell]

/-- The quantum success probability strictly exceeds the classical score. -/
theorem quantum_score_gt_classical :
    successFromBell 8 22 < successFromBell 8.00685 22 := by
  norm_num [successFromBell]

/-- Both printed probabilities agree with the exact scores to better than 10⁻⁶. -/
theorem printed_scores_round :
    |successFromBell 8 22 - 0.681818| < 0.000001 ∧
      |successFromBell 8.00685 22 - 0.681974| < 0.000001 := by
  rw [classical_score_exact, quantum_score_exact]
  norm_num [abs_lt]

end QatlibQuantumEntanglement.Papers.BoundComm12
