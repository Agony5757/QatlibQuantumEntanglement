module

public import QatlibQuantumEntanglement.Papers.MubMaps17.CenteredProjectors
import QatlibQuantumEntanglement.Papers.AffRealign23.AffinePositivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the MUB map on centered covariance data

arXiv:1708.05181v3, §II, Eqs. (4)–(6) and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubMaps17

open Matrix
open scoped ComplexOrder

variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable [Fintype J] [DecidableEq J]

/-- The Eq. (4) map on a normalized input, with X its traceless part. -/
noncomputable def mubImage (P : A → J → Matrix I I ℂ) (O : A → Matrix J J ℝ)
    (X : Matrix I I ℂ) : Matrix I I ℂ :=
  (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) • 1 -
    ((((Fintype.card I : ℝ) - 1)⁻¹ : ℝ) : ℂ) •
      combineProjectors P (fun a => O a *ᵥ fun j => (X * P a j).trace.re)

/-- The source MUB map is positive and has trace one for the stated
centered purity and mutually unbiased projector hypotheses. -/
theorem mubImage_posSemidef
    (P : A → J → Matrix I I ℂ) (O : A → Matrix J J ℝ) (X : Matrix I I ℂ)
    (hd : 2 ≤ Fintype.card I) (hX : X.IsHermitian) (htr : X.trace = 0)
    (hPurity : (X * X).trace.re ≤ ((Fintype.card I : ℝ) - 1) / (Fintype.card I : ℝ))
    (hP : ∀ a j, (P a j).IsHermitian) (hPTrace : ∀ a j, (P a j).trace = 1)
    (hComplete : ∀ a, ∑ j, P a j = 1)
    (hGram : ∀ a i b j, (P a i * P b j).trace.re =
      if a = b then if i = j then 1 else 0 else 1 / (Fintype.card I : ℝ))
    (hO : ∀ a, (O a)ᵀ * O a = 1) (ε : A → ℝ) (hcols : ∀ a j, ∑ i, O a i j = ε a) :
    (mubImage P O X).PosSemidef ∧ (mubImage P O X).trace = 1 := by
  let d : ℝ := Fintype.card I
  let x (a : A) (j : J) := (X * P a j).trace.re
  let y (a : A) := O a *ᵥ x a
  let R := combineProjectors P y
  have hd₂ : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hd
  have hd0 : 0 < d := by linarith
  have hd₁ : 0 < d - 1 := by linarith
  have hXzero a : ∑ j, x a j = 0 := by
    dsimp only [x]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hComplete a, Matrix.mul_one, htr,
      Complex.zero_re]
  have hYzero a : ∑ j, y a j = 0 :=
    coefficientMix_sum_zero (O a) (x a) (ε a) (hXzero a) (hcols a)
  have hRtr : R.trace = 0 := by
    change (combineProjectors P y).trace = 0
    simp only [combineProjectors, Matrix.trace_sum, Matrix.trace_smul, hPTrace, smul_eq_mul, mul_one,
      ← Complex.ofReal_sum, hYzero, Finset.sum_const_zero, Complex.ofReal_zero]
  have hRh : R.IsHermitian := by
    apply isSelfAdjoint_sum
    intro a _
    apply isSelfAdjoint_sum
    intro j _
    exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (hP a j)
  have hR2 : (R * R).trace.re ≤ (d - 1) / d := by
    change (combineProjectors P y * combineProjectors P y).trace.re ≤ _
    rw [combineProjectors_trace_square P y _ hYzero hGram]
    simp only [y, coefficientMix_sum_sq _ _ (hO _)]
    exact (centered_overlap_sq_sum_le P X hX htr hP hComplete _ hGram).trans hPurity
  let Y := mubImage P O X
  have hY : Y = ((d⁻¹ : ℝ) : ℂ) • 1 - (((d - 1)⁻¹ : ℝ) : ℂ) • R := rfl
  have hYh : Y.IsHermitian := by
    rw [hY]
    have hOne : (1 : Matrix I I ℂ).IsHermitian := Matrix.isHermitian_one
    exact (IsSelfAdjoint.smul (Complex.conj_ofReal _) hOne).sub
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) hRh)
  have htrace : Y.trace = 1 := by
    rw [hY, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hRtr, Matrix.trace_one,
      smul_zero, sub_zero, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    change ((d⁻¹ * d : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ hd0.ne', Complex.ofReal_one]
  have htrace2 : (Y * Y).trace.re = d⁻¹ + (d - 1)⁻¹ ^ 2 * (R * R).trace.re := by
    have hleft : d⁻¹ * d⁻¹ * d = d⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hd0.ne', mul_one]
    rw [hY, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hRtr, smul_eq_mul, mul_zero,
      sub_zero, zero_sub, sub_neg_eq_add, ← mul_assoc, Complex.add_re, Complex.natCast_re,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, pow_two]
    change d⁻¹ * d⁻¹ * d + (d - 1)⁻¹ * (d - 1)⁻¹ * (R * R).trace.re = _
    rw [hleft]
  have hscale : d⁻¹ + (d - 1)⁻¹ ^ 2 * ((d - 1) / d) = (d - 1)⁻¹ := by
    field_simp [hd0.ne', hd₁.ne']
    ring
  have hbound : (Y * Y).trace.re ≤ (d - 1)⁻¹ := by
    rw [htrace2]
    calc
      _ ≤ d⁻¹ + (d - 1)⁻¹ ^ 2 * ((d - 1) / d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hR2 (sq_nonneg _))
      _ = _ := hscale
  refine ⟨?_, htrace⟩
  apply QatlibQuantumEntanglement.Papers.AffRealign23.posSemidef_of_trace_purity hYh
  · simp [htrace]
  · rw [htrace, Complex.one_re, one_pow]
    change (d - 1) * (Y * Y).trace.re ≤ 1
    calc
      _ ≤ (d - 1) * (d - 1)⁻¹ := mul_le_mul_of_nonneg_left hbound hd₁.le
      _ = _ := mul_inv_cancel₀ hd₁.ne'

end QatlibQuantumEntanglement.Papers.MubMaps17
