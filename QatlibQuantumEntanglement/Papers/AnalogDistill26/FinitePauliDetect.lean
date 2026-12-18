module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Pauli error-detection probabilities

ArXiv:2603.10843v2, Corollary 1 and Eq. (17): finite acceptance and conditional
fidelity formulas are normalized before any asymptotic or GUE averaging.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AnalogDistill26

/-- Acceptance probability of `m` independent random Hadamard-basis outcomes. -/
noncomputable def hadamardAccept (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- Zero test pairs give a trivially accepted check. -/
theorem hadamardAccept_zero : hadamardAccept 0 = 1 := by
  norm_num [hadamardAccept]

/-- Each additional independent test pair halves the erroneous acceptance probability. -/
theorem hadamardAccept_succ (m : ℕ) :
    hadamardAccept (m + 1) = hadamardAccept m / 2 := by
  unfold hadamardAccept
  rw [pow_succ]
  ring

/-- Finite Hadamard acceptance is positive. -/
theorem hadamardAccept_pos (m : ℕ) : 0 < hadamardAccept m := by
  unfold hadamardAccept
  positivity

/-- Finite Hadamard acceptance is at most one. -/
theorem hadamardAccept_le_one (m : ℕ) : hadamardAccept m ≤ 1 := by
  unfold hadamardAccept
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Leading accepted nonidentity-error weight before the Pauli trace correction. -/
noncomputable def acceptedErrorBase (cI : ℝ) (m : ℕ) : ℝ := (1 - cI) / 2 ^ m

/-- Adding one test pair halves the leading accepted nonidentity-error weight. -/
theorem acceptedErrorBase_succ (cI : ℝ) (m : ℕ) :
    acceptedErrorBase cI (m + 1) = acceptedErrorBase cI m / 2 := by
  unfold acceptedErrorBase
  rw [pow_succ]
  ring

/-- Conditional retained-state overlap with identity weight, accepted error and correction. -/
noncomputable def retainedFidelity (cI acceptedError correction : ℝ) : ℝ :=
  (cI + correction) / (cI + acceptedError)

/-- The retained correction raises the lower fidelity bound without changing acceptance. -/
theorem retainedFidelity_lower {cI acceptedError correction : ℝ}
    (hcI : 0 < cI) (herror : 0 ≤ acceptedError) (hcorr : 0 ≤ correction) :
    cI / (cI + acceptedError) ≤ retainedFidelity cI acceptedError correction := by
  have hden : 0 < cI + acceptedError := add_pos_of_pos_of_nonneg hcI herror
  unfold retainedFidelity
  exact (div_le_div_iff₀ hden hden).2 (by nlinarith)

/-- With correction at most accepted error, conditional fidelity is at most one. -/
theorem retainedFidelity_le_one {cI acceptedError correction : ℝ}
    (hcI : 0 < cI) (herror : 0 ≤ acceptedError) (hcorr : correction ≤ acceptedError) :
    retainedFidelity cI acceptedError correction ≤ 1 := by
  have hden : 0 < cI + acceptedError := add_pos_of_pos_of_nonneg hcI herror
  unfold retainedFidelity
  exact (div_le_one hden).2 (by nlinarith)

/-- Error-free acceptance with zero retained correction gives unit conditional fidelity. -/
theorem retainedFidelity_no_error {cI : ℝ} (hcI : 0 < cI) :
    retainedFidelity cI 0 0 = 1 := by
  unfold retainedFidelity
  field_simp

end QatlibQuantumEntanglement.Papers.AnalogDistill26
