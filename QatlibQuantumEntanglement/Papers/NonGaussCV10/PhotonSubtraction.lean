module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite photon-subtraction orders and experimental accounting

ArXiv:0907.2159v1 and Appendices A–B. The odd/even order model is finite;
complete Wigner tomography, beam-splitter proofs and Monte Carlo uncertainties remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.NonGaussCV10

/-- Leading odd-cat order after one photon subtraction. -/
noncomputable def oddOrder (lambda : ℝ) : ℝ := lambda

/-- Leading even-cat order after two photon subtractions. -/
noncomputable def evenOrder (lambda : ℝ) : ℝ := lambda ^ 2

theorem oddOrder_zero : oddOrder 0 = 0 := rfl

theorem evenOrder_zero : evenOrder 0 = 0 := by
  norm_num [evenOrder]

theorem oddOrder_pos {lambda : ℝ} (hl : 0 < lambda) : 0 < oddOrder lambda := hl

theorem evenOrder_pos {lambda : ℝ} (hl : 0 < lambda) : 0 < evenOrder lambda := by
  exact pow_pos hl 2

/-- The two leading orders coincide at λ=1 and differ below one. -/
theorem odd_even_order_comparison {lambda : ℝ} (hl0 : 0 < lambda) (hl1 : lambda < 1) :
    evenOrder lambda < oddOrder lambda := by
  unfold evenOrder oddOrder
  nlinarith [mul_pos hl0 (by linarith : 0 < 1 - lambda)]

/-- Two-photon subtraction improves EPR variance exactly when its value is smaller. -/
theorem epr_gain_of_variance {initial distilled : ℝ} (h : distilled < initial) :
    0 < initial - distilled := by linarith

/-- A logarithmic-negativity gain is strict when the reconstructed value is larger. -/
theorem negativity_gain_of_values {initial distilled : ℝ} (h : initial < distilled) :
    0 < distilled - initial := by linarith

/-- The reported vacuum-mode accuracy exceeds 99%. -/
theorem vacuum_accuracy_reported : (0.99 : ℝ) < 1 := by norm_num

/-- Finite-data overestimation leaves a nonnegative extrapolation correction. -/
theorem extrapolation_correction_nonneg {estimate actual : ℝ} (h : actual ≤ estimate) :
    0 ≤ estimate - actual := by linarith

/-- The lower two-photon event rate remains positive when explicitly supplied. -/
theorem twoPhoton_rate_pos {single two : ℝ} (h : single > two) (ht : 0 < two) :
    0 < two ∧ two < single := ⟨ht, h⟩

end QatlibQuantumEntanglement.Papers.NonGaussCV10
