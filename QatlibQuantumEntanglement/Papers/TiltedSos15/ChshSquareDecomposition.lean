module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# The untilted CHSH sum of squares in the tilted family

ArXiv:1504.06960v1, Eqs. (1)–(2) and the zero-tilt specialization
of the sum-of-squares construction.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TiltedSos15

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Op (I : Type*) := Matrix I I ℂ

/-- The two CHSH coefficient groups. -/
def bell (A₀ A₁ B₀ B₁ : Op I) : Op I := A₀ * (B₀+B₁) + A₁ * (B₀-B₁)

/-- The sum-of-squares residual operators at zero tilt. -/
noncomputable def plusResidual (A B₀ B₁ : Op I) : Op I :=
  A - ((Real.sqrt 2)⁻¹ : ℝ) • (B₀+B₁)

/-- The difference counterpart to the sum residual. -/
noncomputable def minusResidual (A B₀ B₁ : Op I) : Op I :=
  A - ((Real.sqrt 2)⁻¹ : ℝ) • (B₀-B₁)

private theorem residual_square (A C : Op I) (r : ℝ) (hA : A*A=1) (hC : Commute A C) :
    (A-r•C)*(A-r•C) = 1 - (2*r) • (A*C) + r^2 • (C*C) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hA,
    ← hC.eq]
  module

/-- For commuting Alice–Bob involutions the shifted zero-tilt operator has
the exact two-square decomposition. -/
theorem chsh_sos (A₀ A₁ B₀ B₁ : Op I)
    (hA₀ : A₀*A₀=1) (hA₁ : A₁*A₁=1) (hB₀ : B₀*B₀=1) (hB₁ : B₁*B₁=1)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    (2 * Real.sqrt 2 : ℝ) • 1 - bell A₀ A₁ B₀ B₁ =
      ((Real.sqrt 2)⁻¹ : ℝ) •
        (plusResidual A₀ B₀ B₁ * plusResidual A₀ B₀ B₁ +
          minusResidual A₁ B₀ B₁ * minusResidual A₁ B₀ B₁) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : r^2=1/2 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hscale : r*4 = 2 * Real.sqrt 2 := by
    have ht := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    dsimp [r]
    field_simp
    nlinarith only [ht]
  have hscale' : r*(2*r)=1 := by nlinarith only [hr]
  have hb :
      (B₀+B₁)*(B₀+B₁) + (B₀-B₁)*(B₀-B₁) = (4:ℝ) • (1 : Op I) := by
    calc
      _ = B₀*B₀ + B₀*B₀ + B₁*B₁ + B₁*B₁ := by noncomm_ring
      _ = _ := by rw [hB₀,hB₁]; module
  have hc₀ : Commute A₀ (B₀+B₁) := h₀₀.add_right h₀₁
  have hc₁ : Commute A₁ (B₀-B₁) := h₁₀.sub_right h₁₁
  have hadd : r^2*4 = 2 := by rw [hr]; norm_num
  have hsum :
      plusResidual A₀ B₀ B₁ * plusResidual A₀ B₀ B₁ +
          minusResidual A₁ B₀ B₁ * minusResidual A₁ B₀ B₁ =
        (4:ℝ) • (1 : Op I) - (2*r) • bell A₀ A₁ B₀ B₁ := by
    change (A₀-r•(B₀+B₁))*(A₀-r•(B₀+B₁)) + (A₁-r•(B₀-B₁))*(A₁-r•(B₀-B₁)) = _
    rw [residual_square _ _ _ hA₀ hc₀, residual_square _ _ _ hA₁ hc₁]
    calc
      _ = (2 : ℝ) • (1 : Op I) - (2*r) • bell A₀ A₁ B₀ B₁ +
          r^2 • ((B₀+B₁)*(B₀+B₁) + (B₀-B₁)*(B₀-B₁)) := by unfold bell; module
      _ = _ := by rw [hb, smul_smul, hadd]; module
  rw [hsum]
  change (2 * Real.sqrt 2 : ℝ) • 1 - bell A₀ A₁ B₀ B₁ = r • _
  rw [smul_sub, smul_smul, smul_smul, hscale, hscale', one_smul]

end QatlibQuantumEntanglement.Papers.TiltedSos15
