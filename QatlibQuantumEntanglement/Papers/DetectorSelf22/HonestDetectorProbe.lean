module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The honest additive count in the receiver's self-test

ArXiv:2204.06155v2, Fig. 2(b)–(c), first and second receiver tests.
The finite model has independent added test detections and baseline counts.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DetectorSelf22

/-- The detector's binary flag probability for one calibrated test probe. -/
def flagWeight (η : ℝ) (b : Bool) : ℝ :=
  if b then η else 1-η

/-- In the additive honest detector model, adding one independent
probe increases the expected receiver count by its detection probability. -/
theorem honest_probe_mean {S : Type*} [Fintype S] (p : S → ℝ)
    (h : ∑ s, p s = 1) (count : S → ℝ) (η : ℝ) :
    (∑ s, ∑ b : Bool, p s * flagWeight η b * (count s + if b then 1 else 0)) =
      (∑ s, p s * count s) + η := by
  calc
    _ = ∑ s, (p s * count s + p s * η) := by
      apply Finset.sum_congr rfl
      intro s _
      simp [flagWeight]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]

/-- The ideal independent calibration flags have total weight one for
each single probe. -/
theorem flag_normalized (η : ℝ) : (∑ b : Bool, flagWeight η b) = 1 := by
  simp [flagWeight]

/-- The probability of seeing no flags in all independent calibrated
probes is the product of their missed-detection probabilities. -/
theorem no_flag_probability {S : Type*} [Fintype S] (η : S → ℝ) :
    (∏ s, flagWeight (η s) false) = ∏ s, (1-η s) := by
  simp [flagWeight]

end QatlibQuantumEntanglement.Papers.DetectorSelf22
