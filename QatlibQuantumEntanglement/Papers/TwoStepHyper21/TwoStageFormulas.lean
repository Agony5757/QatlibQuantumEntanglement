module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact two-stage hyperentanglement purification accounting

ArXiv:2101.09006v2, Eqs. (21)–(47). Operational thresholds and optical
implementations remain separate from these finite coefficient identities.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TwoStepHyper21

/-- The general first-stage success denominator, Eq. (22). -/
noncomputable def firstDenominator (pp ps : ℝ) : ℝ := 8 * pp * ps - 2 * pp - 2 * ps + 5

noncomputable def firstGood (pp ps : ℝ) : ℝ :=
  (10 * pp * ps - pp - ps + 1) / firstDenominator pp ps

noncomputable def firstPhase (pp ps : ℝ) : ℝ :=
  (3 * pp + 3 * ps - 6 * pp * ps) / firstDenominator pp ps

noncomputable def firstOther (pp ps : ℝ) : ℝ :=
  2 * (1 - pp) * (1 - ps) / firstDenominator pp ps

/-- F1n+F2n+2F3n=1, including both Ψ± components. -/
theorem first_weights_normalized {pp ps : ℝ} (hd : firstDenominator pp ps ≠ 0) :
    firstGood pp ps + firstPhase pp ps + 2 * firstOther pp ps = 1 := by
  unfold firstGood firstPhase firstOther
  field_simp [hd]
  unfold firstDenominator
  ring

/-- The exact numerator controlling F1n>pp. -/
theorem firstGood_sub_pp {pp ps : ℝ} (hd : firstDenominator pp ps ≠ 0) :
    firstGood pp ps - pp =
      (-8 * pp ^ 2 * ps + 2 * pp ^ 2 + 12 * pp * ps - 6 * pp - ps + 1) /
        firstDenominator pp ps := by
  unfold firstGood
  field_simp [hd]
  unfold firstDenominator
  ring

/-- Positive denominator and gain numerator imply the first fidelity improvement. -/
theorem firstGood_gt_pp {pp ps : ℝ}
    (hd : 0 < firstDenominator pp ps)
    (hn : 0 < -8 * pp ^ 2 * ps + 2 * pp ^ 2 + 12 * pp * ps - 6 * pp - ps + 1) :
    pp < firstGood pp ps := by
  rw [← sub_pos, firstGood_sub_pp (ne_of_gt hd)]
  exact div_pos hn hd

/-- The general second-stage success denominator, Eq. (27). -/
noncomputable def secondDenominator (pp ps pt : ℝ) : ℝ :=
  7 - ps - pp + 4 * pp * ps + 2 * pt * (4 * pp - 1) * (4 * ps - 1)

noncomputable def secondGood (pp ps pt : ℝ) : ℝ :=
  (2 * (1 - pp) * (1 - ps) + pt * (1 - ps - pp + 28 * pp * ps)) /
    secondDenominator pp ps pt

/-- The numerator printed for F2n' in Eq. (29), retained for the erratum. -/
noncomputable def secondPhasePrinted (pp ps pt : ℝ) : ℝ :=
  (ps + pp - 10 * pp * ps - 1 + pt * (5 * ps + 5 * pp + 4 * pp * ps - 5)) /
    secondDenominator pp ps pt

/-- Corrected F2n' numerator: the printed numerator has the opposite sign. -/
noncomputable def secondPhase (pp ps pt : ℝ) : ℝ :=
  (10 * pp * ps - pp - ps + 1 + pt * (5 - 5 * ps - 5 * pp - 4 * pp * ps)) /
    secondDenominator pp ps pt

theorem secondPhase_eq_neg_printed (pp ps pt : ℝ) :
    secondPhase pp ps pt = -secondPhasePrinted pp ps pt := by
  unfold secondPhase secondPhasePrinted
  ring

/-- A rational counterexample to positivity of the printed F2n' coefficient. -/
theorem secondPhasePrinted_negative_example :
    secondPhasePrinted (3 / 5) (4 / 5) 1 < 0 := by
  norm_num [secondPhasePrinted, secondDenominator]

noncomputable def secondOther (pp ps pt : ℝ) : ℝ :=
  (1 - pt) * (ps + pp + 2 - 4 * pp * ps) / secondDenominator pp ps pt

/-- The second-stage coefficients also normalize with two Ψ± components. -/
theorem second_weights_normalized {pp ps pt : ℝ} (hd : secondDenominator pp ps pt ≠ 0) :
    secondGood pp ps pt + secondPhase pp ps pt + 2 * secondOther pp ps pt = 1 := by
  unfold secondGood secondPhase secondOther
  field_simp [hd]
  unfold secondDenominator
  ring

/-- Eq. (35): the ideal efficiency ratio with all three optical efficiencies. -/
noncomputable def efficiencyRatio (p1n p2n p1t p2t etaT etaD etaC : ℝ) : ℝ :=
  4 * p1n * p2n / (p1t * p2t * etaT ^ 6 * etaD ^ 6 * etaC ^ 6)

theorem efficiencyRatio_pos {p1n p2n p1t p2t etaT etaD etaC : ℝ}
    (hn : 0 < p1n) (h2n : 0 < p2n) (h1t : 0 < p1t) (h2t : 0 < p2t)
    (ht : 0 < etaT) (hd : 0 < etaD) (hc : 0 < etaC) :
    0 < efficiencyRatio p1n p2n p1t p2t etaT etaD etaC := by
  unfold efficiencyRatio
  positivity

/-- The first-failure denominator in Eq. (37). -/
noncomputable def failureDenominator (pp ps : ℝ) : ℝ := 1 + ps + 2 * pp - 4 * pp * ps

noncomputable def failureGood (pp ps : ℝ) : ℝ := 3 * pp * (1 - ps) / failureDenominator pp ps

noncomputable def failurePhase (pp ps : ℝ) : ℝ := (1 - pp) * (1 - ps) / failureDenominator pp ps

noncomputable def failureOther (pp ps : ℝ) : ℝ := (1 - pp) * ps / failureDenominator pp ps

theorem failure_weights_normalized {pp ps : ℝ} (hd : failureDenominator pp ps ≠ 0) :
    failureGood pp ps + failurePhase pp ps + 2 * failureOther pp ps = 1 := by
  unfold failureGood failurePhase failureOther
  field_simp [hd]
  unfold failureDenominator
  ring

end QatlibQuantumEntanglement.Papers.TwoStepHyper21
