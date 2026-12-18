module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-photon-subtraction normalization and finite success scaling

ArXiv:1106.1536v1, Eq. (3) and the comparison of `N` independent subtraction
heralds with one herald. Gaussian covariance and transfer-kernel assertions are
outside these scalar normalization declarations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CvOnePhoton11

/-- Positive coefficient of the first normalized Gaussian in Eq. (3). -/
noncomputable def firstGaussianCoeff (delta : ℝ) : ℝ := delta / (delta - 1)

/-- Magnitude of the negative coefficient of the second Gaussian in Eq. (3). -/
noncomputable def secondGaussianCoeff (delta : ℝ) : ℝ := 1 / (delta - 1)

/-- The difference of the two normalized Gaussian states has trace one. -/
theorem gaussian_difference_normalized {delta : ℝ} (hdelta : delta ≠ 1) :
    firstGaussianCoeff delta - secondGaussianCoeff delta = 1 := by
  unfold firstGaussianCoeff secondGaussianCoeff
  field_simp [sub_ne_zero.mpr hdelta]

/-- Printed success probability `(delta-1)/delta`. -/
noncomputable def subtractionSuccess (delta : ℝ) : ℝ := (delta - 1) / delta

/-- Success weight times `delta` is exactly the unnormalized difference weight. -/
theorem subtractionSuccess_mul_delta {delta : ℝ} (hdelta : delta ≠ 0) :
    subtractionSuccess delta * delta = delta - 1 := by
  exact div_mul_cancel₀ _ hdelta

/-- The printed success probability is nonnegative above the normalization threshold. -/
theorem subtractionSuccess_nonneg {delta : ℝ} (hdelta : 1 < delta) :
    0 ≤ subtractionSuccess delta := by
  unfold subtractionSuccess
  positivity

/-- The printed success probability is strictly below one for finite `delta > 1`. -/
theorem subtractionSuccess_lt_one {delta : ℝ} (hdelta : 1 < delta) :
    subtractionSuccess delta < 1 := by
  unfold subtractionSuccess
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Joint success of independent photon-subtraction heralds. -/
noncomputable def independentSubtraction (p : ℝ) (N : ℕ) : ℝ := p ^ N

/-- Success of the protocol using only one photon-subtraction herald. -/
noncomputable def oneSubtraction (p : ℝ) : ℝ := p

/-- At least one independent herald has success at most the single-herald probability. -/
theorem independentSubtraction_le_oneSubtraction {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    independentSubtraction p (N + 1) ≤ oneSubtraction p := by
  unfold independentSubtraction oneSubtraction
  calc
    p ^ (N + 1) = p ^ N * p := pow_succ _ _
    _ ≤ 1 * p := mul_le_mul_of_nonneg_right (pow_le_one₀ hp0 hp1) hp0
    _ = p := one_mul _

end QatlibQuantumEntanglement.Papers.CvOnePhoton11
