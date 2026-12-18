module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite SOTS entropy identities and Haar-regime arithmetic

ArXiv:2504.04802v2, Propositions 1–2, Theorems 2–4 and Eq. (62).
The operational distillability and Haar-concentration proofs remain in the review scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MarkovGap25

/-- Eq. (53) in scalar form: the entropy gap is the SOTS label entropy. -/
theorem eop_gap_identity {s ep i g : ℝ} (hep : ep = s + g) (hi : i = 2 * s + g) :
    2 * ep - i = g := by
  rw [hep, hi]
  ring

/-- Proposition 2's lower bound written as the SOTS mutual-information deficit. -/
theorem sab_eq_half {s i g : ℝ} (hi : i = 2 * s + g) :
    s = (i - g) / 2 := by
  rw [hi]
  ring

/-- Eqs. (112)–(114), the three SOTS mutual informations. -/
noncomputable def sotsIAB (sab g : ℝ) : ℝ := 2 * sab + g

noncomputable def sotsIAC (sac g : ℝ) : ℝ := 2 * sac + g

noncomputable def sotsIABC (sab sac g : ℝ) : ℝ := 2 * sab + 2 * sac + g

/-- Theorem 4's exact mutual-information identity. -/
theorem sots_monogamy_identity (sab sac g : ℝ) :
    sotsIABC sab sac g = sotsIAB sab g + sotsIAC sac g - g := by
  unfold sotsIABC sotsIAB sotsIAC
  ring

/-- Nonnegative EoP gap gives the printed violation of holographic monogamy. -/
theorem sots_monogamy_le {sab sac g : ℝ} (hg : 0 ≤ g) :
    sotsIABC sab sac g ≤ sotsIAB sab g + sotsIAC sac g := by
  rw [sots_monogamy_identity]
  linarith

/-- Eq. (62): twice the Bell-pair entropy is the displayed entropy combination. -/
noncomputable def averageBellEntropy (sa sb sc g : ℝ) : ℝ := (sa + sb - sc - g) / 2

theorem averageBellEntropy_eq (sa sb sc g : ℝ) :
    2 * averageBellEntropy sa sb sc g = sa + sb - sc - g := by
  unfold averageBellEntropy
  ring

/-- The separability threshold exceeds the PPT threshold for a positive minimum share. -/
theorem ppt_lt_separabilityThreshold {nmin : ℝ} (hn : 0 < nmin) :
    1 / 2 < (1 + nmin) / 2 := by
  linarith

/-- The separability threshold lies below 3/4 when nmin<1/2. -/
theorem separabilityThreshold_lt_three_four {nmin : ℝ} (hn : nmin < 1 / 2) :
    (1 + nmin) / 2 < 3 / 4 := by
  linarith

/-- The concentration lower bound is positive throughout a nonzero-mean weak regime. -/
theorem concentration_positive {value mean eta : ℝ}
    (hmean : 0 < mean) (heta : eta < 1) (hbound : |value - mean| ≤ mean * eta) :
    0 < value := by
  have hlower : -|value - mean| ≤ value - mean := neg_abs_le _
  have hpositive : 0 < mean * (1 - eta) := mul_pos hmean (by linarith)
  linarith

end QatlibQuantumEntanglement.Papers.MarkovGap25
