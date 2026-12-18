module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite exponent and monogamy arithmetic for long-range distillation

ArXiv:2504.02926v2, Eqs. (5)–(13). These declarations do not replace
its asymptotic integrability argument, explicit quantum states or numerical free-fermion evidence.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LongRange25

/-- Every nonnegative term in a finite monogamy sum is below the common upper bound. -/
theorem monogamy_each_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {bound : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hbound : (∑ i, f i) ≤ bound) (i : ι) : f i ≤ bound := by
  exact (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)).trans hbound

/-- The fractional-power coefficient denominator in Eq. (9). -/
noncomputable def entropyDenominator (alpha : ℝ) : ℝ := 3 * alpha - alpha ^ 2 - 2

theorem entropyDenominator_factor (alpha : ℝ) :
    entropyDenominator alpha = (alpha - 1) * (2 - alpha) := by
  unfold entropyDenominator
  ring

theorem entropyDenominator_pos {alpha : ℝ} (ha1 : 1 < alpha) (ha2 : alpha < 2) :
    0 < entropyDenominator alpha := by
  rw [entropyDenominator_factor]
  exact mul_pos (by linarith) (by linarith)

/-- The area-law coefficient denominator in Eq. (9). -/
noncomputable def areaDenominator (alpha : ℝ) : ℝ := alpha ^ 2 - 3 * alpha + 2

theorem areaDenominator_factor (alpha : ℝ) :
    areaDenominator alpha = (alpha - 1) * (alpha - 2) := by
  unfold areaDenominator
  ring

theorem areaDenominator_pos {alpha : ℝ} (ha : 2 < alpha) : 0 < areaDenominator alpha := by
  rw [areaDenominator_factor]
  exact mul_pos (by linarith) (by linarith)

theorem entropyDenominator_two : entropyDenominator 2 = 0 := by
  norm_num [entropyDenominator]

theorem areaDenominator_two : areaDenominator 2 = 0 := by
  norm_num [areaDenominator]

/-- The fractional exponent is positive and below one for 1<α<2. -/
theorem entropyExponent_bounds {alpha : ℝ} (ha1 : 1 < alpha) (ha2 : alpha < 2) :
    0 < 2 - alpha ∧ 2 - alpha < 1 := by
  constructor <;> linarith

/-- Eq. (13) decays faster than r^(-D) whenever α>1. -/
theorem dimensionalExponent_lt (D alpha : ℝ) (ha : 1 < alpha) :
    1 - D - alpha < -D := by
  linarith

/-- Positive ε approaches both printed optimal exponents from their allowed side. -/
theorem nearOptimal_exponents (D epsilon : ℝ) (he : 0 < epsilon) :
    1 < 1 + epsilon ∧ D < D + epsilon := by
  constructor <;> linarith

/-- The positive prefactor in the one-dimensional interval formula Eq. (11). -/
noncomputable def intervalCoefficient (c na nb logd : ℝ) : ℝ := c * na * nb * logd / 2

theorem intervalCoefficient_nonneg {c na nb logd : ℝ}
    (hc : 0 ≤ c) (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hd : 0 ≤ logd) :
    0 ≤ intervalCoefficient c na nb logd := by
  unfold intervalCoefficient
  positivity

/-- The D-dimensional prefactor includes the unit-sphere area, as in Eq. (13). -/
noncomputable def dimensionalCoefficient (c na nb logd area : ℝ) : ℝ :=
  c * na * nb * logd / area

theorem dimensionalCoefficient_nonneg {c na nb logd area : ℝ}
    (hc : 0 ≤ c) (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hd : 0 ≤ logd) (ha : 0 < area) :
    0 ≤ dimensionalCoefficient c na nb logd area := by
  unfold dimensionalCoefficient
  positivity

end QatlibQuantumEntanglement.Papers.LongRange25
