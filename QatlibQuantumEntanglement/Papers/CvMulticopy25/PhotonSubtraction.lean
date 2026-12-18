module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite continuous-variable simplification identities

ArXiv:2509.15065v1, Eqs. (12)–(21), (34) and (43)–(49).
These are scalar specializations; the infinite-dimensional circuit and limit remain outside this module.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvMulticopy25

/-- Pure-state probability Pσ for the auxiliary two-mode squeezed state. -/
noncomputable def pSigma (lambda T : ℝ) : ℝ :=
  (1 - lambda ^ 2) / (1 - (1 - T) ^ 2 * lambda ^ 2)

/-- Unit transmittance reduces Pσ to the vacuum probability of the original TMSV state. -/
theorem pSigma_one (lambda : ℝ) : pSigma lambda 1 = 1 - lambda ^ 2 := by
  simp [pSigma]

/-- Zero transmittance makes the auxiliary state vacuum and Pσ equal to one. -/
theorem pSigma_zero (lambda : ℝ) (h : 1 - lambda ^ 2 ≠ 0) : pSigma lambda 0 = 1 := by
  simp [pSigma, h]

/-- Removing a Gaussian projection with probability strictly between zero and one boosts success. -/
theorem success_boost {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) : p < p / q := by
  rw [lt_div_iff₀ hq]
  nlinarith

/-- The auxiliary squeezing parameter is reduced by the factor 1-T. -/
def reducedSqueezing (lambda T : ℝ) : ℝ := (1 - T) * lambda

/-- The reduced-squeezing endpoints are zero and the original squeezing. -/
theorem reducedSqueezing_endpoints (lambda : ℝ) :
    reducedSqueezing lambda 1 = 0 ∧ reducedSqueezing lambda 0 = lambda := by
  norm_num [reducedSqueezing]

/-- Fock coefficient of the finite two-copy output at photon number n. -/
def outputCoefficient (mu : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) ^ 2 + 3 * n + 4) * mu ^ n

/-- The first three output coefficients are 4, 8μ and 14μ². -/
theorem outputCoefficient_first_three (mu : ℝ) :
    outputCoefficient mu 0 = 4 ∧ outputCoefficient mu 1 = 8 * mu ∧
      outputCoefficient mu 2 = 14 * mu ^ 2 := by
  norm_num [outputCoefficient]

/-- The tunable polynomial at κ=1 recovers the original two-copy polynomial. -/
theorem kappa_one_coefficient (n : ℕ) :
    (n : ℝ) ^ 2 + 3 * n + 2 + 2 * (1 : ℝ) ^ 2 = (n : ℝ) ^ 2 + 3 * n + 4 := by
  ring

/-- Effective transmittance of the lossy auxiliary channel. -/
noncomputable def lossyTransmittance (eta T : ℝ) : ℝ := eta * (1 - T) / (1 - eta * T)

/-- Eq. (34) preserves the fraction of input signal reaching the output modes. -/
theorem lossyTransmittance_signal (eta T : ℝ) (h : 1 - eta * T ≠ 0) :
    lossyTransmittance eta T * (1 - eta * T) = eta * (1 - T) := by
  unfold lossyTransmittance
  field_simp [h]

/-- The auxiliary lossy-channel transmittance is bounded by the original transmittance. -/
theorem lossyTransmittance_le {eta T : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    lossyTransmittance eta T ≤ eta := by
  have hprod : eta * T ≤ T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right heta1 hT0
  have hden : 0 < 1 - eta * T := by nlinarith
  have hsq : 0 ≤ eta * T * (1 - eta) :=
    mul_nonneg (mul_nonneg heta0 hT0) (sub_nonneg.mpr heta1)
  unfold lossyTransmittance
  rw [div_le_iff₀ hden]
  nlinarith

end QatlibQuantumEntanglement.Papers.CvMulticopy25
