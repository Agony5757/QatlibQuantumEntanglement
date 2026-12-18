module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence and global-depolarizing distillation formulas

ArXiv:2504.06175v2, Eqs. (1)–(6) and (10)–(14).
The global-noise parameter n counts the affected qubits at the insertion shown in Figs. 3 and 11.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BasicNoise25

/-- Acceptance probability for two independent bit-flip channels. -/
def acceptance (p q : ℝ) : ℝ := (1 - p) * (1 - q) + p * q

/-- Postselected fidelity for ideal Z2B recurrence. -/
noncomputable def outputFidelity (p q : ℝ) : ℝ :=
  (1 - p) * (1 - q) / acceptance p q

/-- The larger of the two input Bell fidelities. -/
def inputFidelity (p q : ℝ) : ℝ := max (1 - p) (1 - q)

/-- Interchanging the two inputs leaves acceptance unchanged. -/
theorem acceptance_comm (p q : ℝ) : acceptance p q = acceptance q p := by
  unfold acceptance
  ring

/-- The accepted output error is pq/ps. -/
theorem output_error_mul_acceptance {p q : ℝ} (h : acceptance p q ≠ 0) :
    p * q / acceptance p q * acceptance p q = p * q := by
  field_simp [h]

/-- Accepted error and fidelity weights sum to one. -/
theorem accepted_weights_sum {p q : ℝ} (h : acceptance p q ≠ 0) :
    p * q / acceptance p q + outputFidelity p q = 1 := by
  unfold outputFidelity acceptance at *
  field_simp [h]
  ring

/-- Eq. (3): the fidelity gain for p≤q. -/
theorem fidelity_gain {p q : ℝ} (hpq : p ≤ q) (h : acceptance p q ≠ 0) :
    outputFidelity p q - inputFidelity p q = p * (1 - p) * (1 - 2 * q) / acceptance p q := by
  have hmax : inputFidelity p q = 1 - p := by
    unfold inputFidelity
    rw [max_eq_left (by linarith : 1 - q ≤ 1 - p)]
  rw [hmax]
  unfold outputFidelity acceptance at *
  field_simp [h]
  ring

/-- Eq. (3) is strict throughout the printed nontrivial parameter range. -/
theorem fidelity_improvement {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2) :
    inputFidelity p q < outputFidelity p q := by
  have hp1 : 0 < 1 - p := by linarith
  have hq1 : 0 < 1 - q := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le hp hpq
  have hprod : 0 < (1 - p) * (1 - q) := mul_pos hp1 hq1
  have hpq0 : 0 ≤ p * q := mul_nonneg hp.le hq0.le
  have hacc : 0 < acceptance p q := by
    unfold acceptance
    positivity
  have hgain := fidelity_gain hpq (ne_of_gt hacc)
  have hnum : 0 < p * (1 - p) * (1 - 2 * q) := by
    exact mul_pos (mul_pos hp hp1) (by linarith)
  have : 0 < outputFidelity p q - inputFidelity p q := by
    rw [hgain]
    exact div_pos hnum hacc
  linarith

/-- Acceptance for the three-pair ZX3B bit-flip model. -/
noncomputable def zxAcceptance (p q : ℝ) : ℝ := (1 - 2 * p / 3) * (1 - 2 * q / 3) + 4 * p * q / 9

/-- Postselected fidelity for the ZX3B bit-flip model. -/
noncomputable def zxFidelity (p q : ℝ) : ℝ :=
  ((1 - p) * (1 - q) + p * q / 9) / zxAcceptance p q

/-- Expanded acceptance polynomial in Eq. (6). -/
theorem zxAcceptance_expand (p q : ℝ) :
    zxAcceptance p q = 1 - 2 * (p + q) / 3 + 8 * p * q / 9 := by
  unfold zxAcceptance
  ring

/-- Equal 1/4 bit-flip probabilities give a strict ZX3B improvement. -/
theorem zx_improvement_example :
    (3 / 4 : ℝ) < zxFidelity (1 / 4) (1 / 4) := by
  norm_num [zxFidelity, zxAcceptance]

/-- The 1/2 endpoint is neutral rather than an improvement region. -/
theorem zx_neutral_endpoint :
    zxFidelity (1 / 2) (1 / 2) = 1 / 2 := by
  norm_num [zxFidelity, zxAcceptance]

/-- Acceptance under global depolarizing noise on n affected qubits. -/
noncomputable def globalAcceptance (n : ℕ) (lam pa : ℝ) : ℝ :=
  (1 - lam) * pa + lam / (2 : ℝ) ^ (n - 1)

/-- Postselected Bell fidelity under the same global noise. -/
noncomputable def globalFidelity (n : ℕ) (lam pa F : ℝ) : ℝ :=
  ((1 - lam) * F * pa + lam / (2 : ℝ) ^ (n + 1)) / globalAcceptance n lam pa

/-- The ideal two-pair acceptance in Eq. (13). -/
theorem globalAcceptance_two (lam : ℝ) : globalAcceptance 2 lam 1 = 1 - lam / 2 := by
  norm_num [globalAcceptance] ; ring

/-- The ideal two-pair fidelity in Eq. (13). -/
theorem globalFidelity_two (lam : ℝ) :
    globalFidelity 2 lam 1 1 = (1 - 7 * lam / 8) / (1 - lam / 2) := by
  norm_num [globalFidelity, globalAcceptance] ; ring

/-- The ideal three-pair acceptance in Eq. (14). -/
theorem globalAcceptance_three (lam : ℝ) : globalAcceptance 3 lam 1 = 1 - 3 * lam / 4 := by
  norm_num [globalAcceptance] ; ring

/-- The ideal three-pair fidelity in Eq. (14). -/
theorem globalFidelity_three (lam : ℝ) :
    globalFidelity 3 lam 1 1 = (1 - 15 * lam / 16) / (1 - 3 * lam / 4) := by
  norm_num [globalFidelity, globalAcceptance] ; ring

/-- Z2B strictly improves on the larger input fidelity for 0<λ<1. -/
theorem globalTwo_improvement {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    1 - 3 * lam / 4 < globalFidelity 2 lam 1 1 := by
  have hacc : 0 < 1 - lam / 2 := by linarith
  rw [globalFidelity_two, lt_div_iff₀ hacc]
  nlinarith [sq_nonneg lam]

/-- ZX3B strictly improves on the larger input fidelity for 0<λ<1. -/
theorem globalThree_improvement {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    1 - 3 * lam / 4 < globalFidelity 3 lam 1 1 := by
  have hacc : 0 < 1 - 3 * lam / 4 := by linarith
  rw [globalFidelity_three, lt_div_iff₀ hacc]
  nlinarith [sq_nonneg lam]

end QatlibQuantumEntanglement.Papers.BasicNoise25
