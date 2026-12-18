module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent bosonic error branches and the conditional abort rule

ArXiv:2503.09700v3, §2, especially protocol step 7 and Eq. (67). The rule
aborts on equality as well as below the chosen cutoff.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BosonicDist26

/-- Weight of two independent error branches. -/
def jointErrorWeight (p q : ℝ) : ℝ := p * q

/-- Probability that neither of two independent error branches occurs. -/
def independentSurvival (p q : ℝ) : ℝ := (1 - p) * (1 - q)

/-- The two-error and survival weights satisfy the inclusion-exclusion identity. -/
theorem independentSurvival_expand (p q : ℝ) :
    independentSurvival p q = 1 - p - q + jointErrorWeight p q := by
  unfold independentSurvival jointErrorWeight
  ring

/-- Independence bounds joint survival by the first branch's survival probability. -/
theorem independentSurvival_le_left {p q : ℝ}
    (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    independentSurvival p q ≤ 1 - p := by
  unfold independentSurvival
  have h := mul_le_mul_of_nonneg_left (show 1 - q ≤ 1 by linarith) (show 0 ≤ 1 - p by linarith)
  nlinarith

/-- Protocol step 7: abort when expected fidelity is at most `fcut`. -/
def abort (expected fcut : ℝ) : Prop := expected ≤ fcut

/-- Equality with the cutoff belongs to the abort branch. -/
theorem abort_at_cutoff (fcut : ℝ) : abort fcut fcut := by
  exact le_rfl

/-- A retained branch has expected fidelity strictly above the cutoff. -/
theorem retained_above_cutoff {expected fcut : ℝ} (h : ¬ abort expected fcut) :
    fcut < expected := by
  exact not_le.mp h

/-- A positive expected fidelity is retained at zero cutoff. -/
theorem zero_cutoff_retains {expected : ℝ} (h : 0 < expected) : ¬ abort expected 0 := by
  exact not_le_of_gt h

/-- Monotonicity of the abort rule in the expected fidelity. -/
theorem abort_mono {expected expected' fcut : ℝ}
    (h : expected' ≤ expected) : abort expected fcut → abort expected' fcut := by
  exact fun ha => le_trans h ha

end QatlibQuantumEntanglement.Papers.BosonicDist26
