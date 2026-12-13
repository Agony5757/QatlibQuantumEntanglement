module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coincidence normalization and projection contrast

ArXiv:2509.21052v1, Eqs. (11), (14), (15), and (17).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OpticDisord25

/-- The normalized correlation of four joint coincidence intensities. -/
noncomputable def correlation (r₁₁ r₁₂ r₂₁ r₂₂ : ℝ) : ℝ :=
  (r₁₁ - r₁₂ - r₂₁ + r₂₂) / (r₁₁ + r₁₂ + r₂₁ + r₂₂)

/-- A positive common exposure factor drops out of the observed correlation. -/
theorem correlation_scale (k a b c d : ℝ) (hk : 0 < k) :
    correlation (k * a) (k * b) (k * c) (k * d) = correlation a b c d := by
  unfold correlation
  have hn : k * a - k * b - k * c + k * d = k * (a - b - c + d) := by ring
  have hd : k * a + k * b + k * c + k * d = k * (a + b + c + d) := by ring
  rw [hn, hd, mul_div_mul_left _ _ (ne_of_gt hk)]

/-- Nonnegative coincidence counts and positive total give a signed
correlation in the unit interval. -/
theorem correlation_abs_le_one (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 < a + b + c + d) :
    |correlation a b c d| ≤ 1 := by
  rw [correlation, abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul, abs_le]
  constructor <;> linarith

/-- In the two-amplitude model, the interference-minus-reference contrast
of Eqs. (11) and (14) reduces to the ratio in Eq. (15). The phases enter
only through the real interference coefficient. -/
theorem contrast_eq (k u v phaseCos : ℝ) (hk : k ≠ 0) :
    (k * ((u ^ 2 + v ^ 2) - 2 * u * v * phaseCos) - k * (u ^ 2 + v ^ 2)) /
      (k * (u ^ 2 + v ^ 2)) = (-2 * u * v * phaseCos) / (u ^ 2 + v ^ 2) := by
  have hn :
      k * ((u ^ 2 + v ^ 2) - 2 * u * v * phaseCos) - k * (u ^ 2 + v ^ 2) =
        k * (-2 * u * v * phaseCos) := by ring
  rw [hn, mul_div_mul_left _ _ hk]

end QatlibQuantumEntanglement.Papers.OpticDisord25
