module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite certificates for delayed distillability

ArXiv:1005.0687v2, Eqs. (IV.4), (V.3)–(V.7). The master-equation solution
and numerical dynamics remain outside these exact scalar certificates.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DelayedBirth10

/-- Reduction negativity from the least reduction-matrix eigenvalue. -/
noncomputable def reductionNegativity (lambda : ℝ) : ℝ := max 0 (-lambda)

theorem reductionNegativity_nonneg (lambda : ℝ) : 0 ≤ reductionNegativity lambda := by
  unfold reductionNegativity
  exact le_max_left _ _

theorem reductionNegativity_of_negative {lambda : ℝ} (h : lambda < 0) :
    reductionNegativity lambda = -lambda := by
  unfold reductionNegativity
  exact max_eq_right (by linarith)

theorem reductionNegativity_of_nonneg {lambda : ℝ} (h : 0 ≤ lambda) :
    reductionNegativity lambda = 0 := by
  unfold reductionNegativity
  exact max_eq_left (by linarith)

theorem reductionNegativity_pos {lambda : ℝ} (h : lambda < 0) :
    0 < reductionNegativity lambda := by
  rw [reductionNegativity_of_negative h]
  linarith

/-- The radicand in the initial realignment formula Eq. (IV.4). -/
noncomputable def boundRadicand (alpha : ℝ) : ℝ := 3 * alpha ^ 2 - 15 * alpha + 19

theorem one_lt_boundRadicand {alpha : ℝ} (h : 3 < alpha) : 1 < boundRadicand alpha := by
  unfold boundRadicand
  nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 3 * alpha - 6)]

/-- A two-level coherence block entering the reduction principal minors. -/
noncomputable def coherenceMinor (population coherence : ℝ) : ℝ := population - coherence ^ 2

theorem coherenceMinor_negative {population coherence : ℝ}
    (h : population < coherence ^ 2) : coherenceMinor population coherence < 0 := by
  unfold coherenceMinor
  linarith

theorem reductionViolation_of_negative_minor {population coherence : ℝ}
    (h : coherenceMinor population coherence < 0) :
    0 < -coherenceMinor population coherence := by
  linarith

/-- The reported reduction-criterion time is strictly later than the PPT transition time. -/
theorem reported_delayed_time_order : (0.49 : ℝ) < 0.78 := by norm_num

theorem reported_delayed_time_gap : (0 : ℝ) < 0.78 - 0.49 := by norm_num

end QatlibQuantumEntanglement.Papers.DelayedBirth10
