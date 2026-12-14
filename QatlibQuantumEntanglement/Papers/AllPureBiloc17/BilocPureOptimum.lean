module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Schmidt sources in the bilocality inequality

ArXiv:1702.00333v1, Eqs. (6)–(8): every pair of entangled pure states violates the
bilocality inequality `√|I| + √|J| ≤ 2`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AllPureBiloc17

/-- Bilocal value `S = 2 √(cos α cos γ) + 2 √(c q sin α sin γ)` of Eqs. (6)–(8) for pure
Schmidt sources with `k = c q = (2 c₀ c₁)(2 q₀ q₁)`. -/
noncomputable def bilocPure (k α γ : ℝ) : ℝ :=
  2 * Real.sqrt (Real.cos α * Real.cos γ) + 2 * Real.sqrt (k * Real.sin α * Real.sin γ)

/-- Eq. (8): for planar settings in the first quadrant the bilocal value is at most `2 √(1 + k)`. -/
theorem bilocPure_le (k α γ : ℝ) (hk : 0 ≤ k) (hα0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ Real.pi / 2) :
    bilocPure k α γ ≤ 2 * Real.sqrt (1 + k) := by
  have hcosα : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcosγ : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα0, by linarith⟩
  have hsinγ : 0 ≤ Real.sin γ := Real.sin_nonneg_of_mem_Icc ⟨hγ0, by linarith⟩
  set p := Real.sqrt (Real.cos α * Real.cos γ) with hp_def
  set q := Real.sqrt (k * Real.sin α * Real.sin γ) with hq_def
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = Real.cos α * Real.cos γ := Real.sq_sqrt (mul_nonneg hcosα hcosγ)
  have hq2 : q ^ 2 = k * Real.sin α * Real.sin γ := Real.sq_sqrt (by positivity)
  have hsum : Real.cos α * Real.cos γ + Real.sin α * Real.sin γ ≤ 1 := by
    rw [← Real.cos_sub]; exact Real.cos_le_one _
  have key : p + q ≤ Real.sqrt (1 + k) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    by_cases hk0 : k = 0
    · subst hk0
      have hq0 : q = 0 := by simp [hq_def]
      rw [hq0]
      nlinarith [hp2, hsum]
    · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
      have hcs : (1 + k) * (p ^ 2 + q ^ 2 / k) - (p + q) ^ 2 = (k * p - q) ^ 2 / k := by
        field_simp; ring
      have h1 : (p + q) ^ 2 ≤ (1 + k) * (p ^ 2 + q ^ 2 / k) := by
        have hnonneg : 0 ≤ (k * p - q) ^ 2 / k := by positivity
        linarith
      have h2eq : p ^ 2 + q ^ 2 / k = Real.cos α * Real.cos γ + Real.sin α * Real.sin γ := by
        rw [hp2, hq2]; field_simp
      have h3 : (1 + k) * (p ^ 2 + q ^ 2 / k) ≤ 1 + k := by
        have hprod := mul_le_mul_of_nonneg_left (h2eq.trans_le hsum) hkpos.le
        nlinarith
      nlinarith [sq_nonneg (p + q)]
  unfold bilocPure
  change 2 * p + 2 * q ≤ 2 * Real.sqrt (1 + k)
  linarith

/-- Eq. (7)–(8): equality holds at `cos α = cos γ = 1 / √(1 + k)`. -/
theorem bilocPure_eq (k α γ : ℝ) (hk0 : 0 < k)
    (hcosα : Real.cos α = 1 / Real.sqrt (1 + k)) (hsinα : Real.sin α = Real.sqrt (k / (1 + k)))
    (hcosγ : Real.cos γ = 1 / Real.sqrt (1 + k)) (hsinγ : Real.sin γ = Real.sqrt (k / (1 + k))) :
    bilocPure k α γ = 2 * Real.sqrt (1 + k) := by
  have h1 : 0 < 1 + k := by linarith
  have hs1 : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt h1.le
  unfold bilocPure
  rw [hcosα, hcosγ, hsinα, hsinγ]
  have ha : Real.sqrt ((1 / Real.sqrt (1 + k)) * (1 / Real.sqrt (1 + k))) =
      1 / Real.sqrt (1 + k) := by
    rw [← sq, Real.sqrt_sq (by positivity)]
  have hb : k * Real.sqrt (k / (1 + k)) * Real.sqrt (k / (1 + k)) = k ^ 2 / (1 + k) := by
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]; field_simp
  have hsne : Real.sqrt (1 + k) ≠ 0 := Real.sqrt_ne_zero'.2 h1
  rw [ha, hb, Real.sqrt_div (sq_nonneg k), Real.sqrt_sq hk0.le]
  field_simp
  nlinarith

/-- All pairs of entangled pure states (`c > 0`, `q > 0`) violate the bilocal bound `2`. -/
theorem entangled_pure_violate (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    2 < 2 * Real.sqrt (1 + c * q) := by
  have hlt : 1 < 1 + c * q := by nlinarith
  have h := Real.sqrt_lt_sqrt (by norm_num) hlt
  rw [Real.sqrt_one] at h
  nlinarith

end QatlibQuantumEntanglement.Papers.AllPureBiloc17
