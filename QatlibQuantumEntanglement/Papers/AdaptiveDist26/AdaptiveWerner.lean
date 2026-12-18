module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rate and efficiency accounting for adaptive distillation

ArXiv:2504.11670v3, Eq. (8) and the threshold-based DEJMPS-to-QEC rule.
These declarations cover scalar rate algebra, not the simulated optimality envelope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AdaptiveDist26

/-- Rate `k/n` of an `[[n,k,d]]` code. -/
noncomputable def codeRate (k n : ℕ) : ℝ := (k : ℝ) / (n : ℝ)

/-- Increasing logical outputs at fixed block length cannot decrease code rate. -/
theorem codeRate_mono {k l n : ℕ} (hkl : k ≤ l) (hn : 0 < n) :
    codeRate k n ≤ codeRate l n := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity)

/-- The three printed code rates are ordered. -/
theorem printed_codeRates_ordered : codeRate 1 9 ≤ codeRate 2 9 ∧ codeRate 2 9 ≤ codeRate 3 9 := by
  norm_num [codeRate]

/-- Eq. (8): output entanglement divided by input entanglement. -/
noncomputable def efficiency (nIn nOut dIn dOut : ℝ) : ℝ :=
  (nOut * dOut) / (nIn * dIn)

/-- Protocol yield, the rate factor in the efficiency metric. -/
noncomputable def protocolRate (nIn nOut : ℝ) : ℝ := nOut / nIn

/-- Efficiency factors exactly into protocol rate and distillable-entanglement gain. -/
theorem efficiency_eq_rate_mul_gain {nIn nOut dIn dOut : ℝ}
    (hn : nIn ≠ 0) (hd : dIn ≠ 0) :
    efficiency nIn nOut dIn dOut = protocolRate nIn nOut * (dOut / dIn) := by
  unfold efficiency protocolRate
  field_simp

/-- Efficiency is nonnegative for nonnegative populations and entanglement measures. -/
theorem efficiency_nonneg {nIn nOut dIn dOut : ℝ}
    (hn : 0 ≤ nIn) (hno : 0 ≤ nOut) (hd : 0 ≤ dIn) (hdo : 0 ≤ dOut) :
    0 ≤ efficiency nIn nOut dIn dOut := by
  unfold efficiency
  positivity

/-- The deterministic threshold rule for changing from DEJMPS to QEC. -/
def switchToQec (threshold fidelity : ℝ) : Prop := threshold ≤ fidelity

/-- The switch rule is monotone in the available fidelity. -/
theorem switchToQec_mono {threshold f f' : ℝ} (hff' : f ≤ f') :
    switchToQec threshold f → switchToQec threshold f' := by
  exact fun h => le_trans h hff'

/-- Fidelity strictly below the threshold does not trigger the switch. -/
theorem not_switchToQec_of_lt {threshold fidelity : ℝ} (h : fidelity < threshold) :
    ¬ switchToQec threshold fidelity := by
  exact not_le_of_gt h

end QatlibQuantumEntanglement.Papers.AdaptiveDist26
