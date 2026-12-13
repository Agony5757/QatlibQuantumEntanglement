module

public import QatlibQuantumEntanglement.Papers.MacroBell19.FiniteCovariances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The brightness-dependent coincidence visibility

ArXiv:2006.15537v3, Eqs. (12)–(17), using the stated paired-mode moments.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WignerBell20

open Real QatlibQuantumEntanglement.Papers.MacroBell19

/-- Combining the known mode means and covariance yields the
intensity denominator in Eq. (16). -/
theorem paired_intensity_moment {H : Type*} [Fintype H] (w a b : H → ℝ) (g : ℝ)
    (ha : mean w a = 2*g) (hb : mean w b = 2*g)
    (hcov : covariance w a b = 2*(g+g^2)) :
    mean w (fun h => a h*b h) = 2*g+6*g^2 := by
  unfold covariance at hcov
  rw [ha,hb] at hcov
  linarith

/-- Visibility resulting from the source's multi-pair correction. -/
noncomputable def visibility (g : ℝ) : ℝ := (1+g)/(1+3*g)

/-- With positive brightness, the normalized signed coincidence
moment of Eq. (16) is the attenuated ideal fringe. -/
theorem intensity_fringe (g θ : ℝ) (hg : 0 < g) :
    (2*(g+g^2)*(sin θ ^ 2-cos θ ^ 2))/(2*g+6*g^2) =
      -(visibility g * cos (2*θ)) := by
  have hc : 1+3*g ≠ 0 := by linarith
  have hd : 2*g+6*g^2 = 2*g*(1+3*g) := by ring
  rw [hd, visibility, cos_two_mul]
  field_simp [hc,ne_of_gt hg]
  nlinarith [sin_sq_add_cos_sq θ]

/-- The source's Eq. (17) crosses two only below a precise brightness
threshold, obtained without rounding. -/
theorem envelope_violation_iff (g : ℝ) (hg : 0 ≤ g) :
    2 < 2*sqrt 2*visibility g ↔ g < (sqrt 2-1)/(3-sqrt 2) := by
  have hp : 0 < 1+3*g := by linarith
  have h₀ : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h₁ : 0 ≤ sqrt 2 := sqrt_nonneg _
  have h₃ : 0 < 3-sqrt 2 := by nlinarith
  unfold visibility
  rw [← mul_div_assoc, lt_div_iff₀ hp, lt_div_iff₀ h₃]
  constructor <;> intro h <;> linarith

end QatlibQuantumEntanglement.Papers.WignerBell20
