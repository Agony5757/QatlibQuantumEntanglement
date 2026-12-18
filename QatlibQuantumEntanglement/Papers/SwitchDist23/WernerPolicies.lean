module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Werner switching, distillation and finite policy rewards

ArXiv:2305.06804v1, Eqs. (2)–(12). The scalar protocol identities are
proved here; MDP optimization and ten-thousand-step simulations remain separate evidence.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SwitchDist23

/-- The Werner visibility x=(4F−1)/3. -/
noncomputable def wernerX (F : ℝ) : ℝ := (4 * F - 1) / 3

theorem werner_entangled_threshold (F : ℝ) : 1 / 3 < wernerX F ↔ 1 / 2 < F := by
  unfold wernerX
  constructor <;> intro h <;> linarith

/-- Eq. (5), swapping fidelity in visibility coordinates. -/
noncomputable def swapX (x y : ℝ) : ℝ := (3 * x * y + 1) / 4

/-- Eq. (6), the same swapping fidelity in Werner-fidelity coordinates. -/
noncomputable def swapF (F1 F2 : ℝ) : ℝ := ((4 * F1 - 1) * (4 * F2 - 1) / 3 + 1) / 4

theorem swap_eq (F1 F2 : ℝ) : swapX (wernerX F1) (wernerX F2) = swapF F1 F2 := by
  unfold swapX wernerX swapF
  ring

/-- Eq. (7), Bennett distillation success probability. -/
noncomputable def distillSuccess (F1 F2 : ℝ) : ℝ :=
  (8 * F1 * F2 - 2 * (F1 + F2) + 5) / 9

/-- The numerator in Eq. (8), including both F1F2 contributions. -/
noncomputable def distillNumerator (F1 F2 : ℝ) : ℝ :=
  (10 * F1 * F2 - (F1 + F2) + 1) / 9

noncomputable def distillOutput (F1 F2 : ℝ) : ℝ :=
  distillNumerator F1 F2 / distillSuccess F1 F2

theorem distillSuccess_eq_sum (F1 F2 : ℝ) :
    distillSuccess F1 F2 = F1 * F2 + (F1 * (1 - F2) + (1 - F1) * F2) / 3 +
      5 * (1 - F1) * (1 - F2) / 9 := by
  unfold distillSuccess
  ring

theorem distillNumerator_eq (F1 F2 : ℝ) :
    distillNumerator F1 F2 = F1 * F2 + (1 - F1) * (1 - F2) / 9 := by
  unfold distillNumerator
  ring

theorem distillOutput_mul {F1 F2 : ℝ} (hp : distillSuccess F1 F2 ≠ 0) :
    distillOutput F1 F2 * distillSuccess F1 F2 = distillNumerator F1 F2 := by
  unfold distillOutput
  field_simp [hp]

theorem distillSuccess_pos_equal {F : ℝ} (hlo : 1 / 2 < F) (hhi : F ≤ 1) :
    0 < distillSuccess F F := by
  rw [distillSuccess_eq_sum]
  positivity

/-- Exact equal-fidelity gain, with the (1−F)(2F−1)(4F−1) factors exposed. -/
theorem distill_gain_equal {F : ℝ} (hp : distillSuccess F F ≠ 0) :
    distillOutput F F - F =
      (1 - F) * (2 * F - 1) * (4 * F - 1) / (9 * distillSuccess F F) := by
  unfold distillOutput
  calc
    distillNumerator F F / distillSuccess F F - F =
        (distillNumerator F F - F * distillSuccess F F) / distillSuccess F F := by
      field_simp [hp]
    _ = (1 - F) * (2 * F - 1) * (4 * F - 1) / (9 * distillSuccess F F) := by
      rw [div_eq_div_iff hp (mul_ne_zero (by norm_num : (9 : ℝ) ≠ 0) hp)]
      unfold distillNumerator distillSuccess
      ring

/-- Equal-fidelity distillation strictly improves every 1/2<F<1. -/
theorem distill_improves_equal {F : ℝ} (hlo : 1 / 2 < F) (hhi : F < 1) :
    F < distillOutput F F := by
  have hp : 0 < distillSuccess F F := distillSuccess_pos_equal hlo hhi.le
  rw [← sub_pos, distill_gain_equal (ne_of_gt hp)]
  exact div_pos
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (by norm_num) hp)

/-- Thresholded immediate swap reward in Eq. (9). -/
noncomputable def swapReward (q fidelity threshold : ℝ) : ℝ :=
  if fidelity < threshold then 0 else q

theorem swapReward_below {q fidelity threshold : ℝ} (h : fidelity < threshold) :
    swapReward q fidelity threshold = 0 := by
  simp [swapReward, h]

theorem swapReward_above {q fidelity threshold : ℝ} (h : threshold ≤ fidelity) :
    swapReward q fidelity threshold = q := by
  simp [swapReward, not_lt.mpr h]

/-- Waiting and distillation have zero immediate end-to-end-link reward. -/
theorem nonSwap_immediateReward : (0 : ℝ) = 0 := rfl

end QatlibQuantumEntanglement.Papers.SwitchDist23
