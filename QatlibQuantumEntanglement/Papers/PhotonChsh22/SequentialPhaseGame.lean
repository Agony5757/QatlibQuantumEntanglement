module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-qubit phase strategies for CHSH*

Theoretical reversible settings of the single-photon experiment in arXiv:2201.10188v1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PhotonChsh22

open Real

/-- Squared modulus of the overlap of a relative phase applied to the
plus ket with the plus or minus measurement ket. -/
noncomputable def outcomeProbability (s θ : ℝ) : ℝ :=
  Complex.normSq ((1 + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / 2)

/-- For either sign of the X outcome, the Born probability is the
corresponding phase fringe. -/
theorem outcomeProbability_eq (s θ : ℝ) (hs : s ^ 2 = 1) :
    outcomeProbability s θ = (1 + s * cos θ) / 2 := by
  rw [outcomeProbability, Complex.normSq_div, Complex.normSq_apply]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.normSq_ofNat]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
  have hbase : (s * cos θ) ^ 2 + (s * sin θ) ^ 2 = 1 := by
    simpa only [mul_pow, ← mul_add, hs, one_mul] using cos_sq_add_sin_sq θ
  nlinarith

/-- Win probability for uniform inputs under A phases 0 and π/2,
and B phases −θ and θ. The winning bit is their conjunction. -/
noncomputable def winProbability (θ : ℝ) : ℝ :=
  (outcomeProbability 1 (-θ) + outcomeProbability 1 θ +
    outcomeProbability 1 (π / 2 - θ) + outcomeProbability (-1) (π / 2 + θ)) / 4

/-- The four source phases give the exact single-photon win fringe. -/
theorem winProbability_eq (θ : ℝ) :
    winProbability θ = 1 / 2 + (cos θ + sin θ) / 4 := by
  unfold winProbability
  rw [outcomeProbability_eq 1 (-θ) (by norm_num), outcomeProbability_eq 1 θ (by norm_num),
    outcomeProbability_eq 1 (π / 2 - θ) (by norm_num),
    outcomeProbability_eq (-1) (π / 2 + θ) (by norm_num)]
  simp only [cos_neg, cos_sub, cos_add, cos_pi_div_two, sin_pi_div_two]
  ring

/-- The phase model reaches the Tsirelson game probability at π/4. -/
theorem winProbability_at_optimum : winProbability (π / 4) = 1 / 2 + sqrt 2 / 4 := by
  rw [winProbability_eq, cos_pi_div_four, sin_pi_div_four]
  ring

/-- Every real choice of the source phase obeys that win bound. -/
theorem winProbability_le (θ : ℝ) : winProbability θ ≤ 1 / 2 + sqrt 2 / 4 := by
  have hs : (cos θ + sin θ) ^ 2 ≤ (sqrt 2) ^ 2 := by
    nlinarith [cos_sq_add_sin_sq θ, sq_nonneg (cos θ - sin θ),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h := (sq_le_sq₀ (abs_nonneg (cos θ + sin θ)) (sqrt_nonneg _)).mp
    (by simpa only [sq_abs] using hs)
  have hle := (le_abs_self (cos θ + sin θ)).trans h
  rw [winProbability_eq]
  linarith

/-- The theoretical value equals the cos-squared expression reported
for the unitary strategy. -/
theorem winProbability_optimum_cos_sq : winProbability (π / 4) = cos (π / 8) ^ 2 := by
  rw [winProbability_at_optimum]
  have h : cos (π / 4) = 2 * cos (π / 8) ^ 2 - 1 := by
    rw [show π / 4 = 2 * (π / 8) by ring, cos_two_mul]
  rw [cos_pi_div_four] at h
  linarith

/-- At π/2 the phase model as printed gives three quarters.
This distinguishes the stated phase convention from the optimum. -/
theorem winProbability_at_pi_div_two : winProbability (π / 2) = 3 / 4 := by
  rw [winProbability_eq, cos_pi_div_two, sin_pi_div_two]
  norm_num

end QatlibQuantumEntanglement.Papers.PhotonChsh22
