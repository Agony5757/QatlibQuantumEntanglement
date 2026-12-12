module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Witnesses written as a density operator minus a scalar identity

arXiv:1111.5255v1, Theorem 2 and Eq. (5). A scalar shift makes any
finite Hermitian operator positive, and normalization preserves the
sign of every witness expectation.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DensityShift11

open Matrix Unitary
open scoped ComplexOrder

variable {I : Type*} [Fintype I]

private theorem exists_positive_trace_shift [DecidableEq I] [Nonempty I]
    {W : Matrix I I ℂ} (hW : W.IsHermitian) :
    ∃ a : ℝ, 0 ≤ a ∧ (W + (a : ℂ) • 1).PosSemidef ∧
      0 < (W + (a : ℂ) • 1).trace.re := by
  let a := 1 + ∑ i, |hW.eigenvalues i|
  let U := hW.eigenvectorUnitary
  let V := Matrix.diagonal (fun i => (hW.eigenvalues i : ℂ))
  let D := Matrix.diagonal (fun i => ((hW.eigenvalues i + a : ℝ) : ℂ))
  have ha : 0 ≤ a := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hd (i : I) : 0 < hW.eigenvalues i + a := by
    have h1 := Finset.single_le_sum (f := fun j => |hW.eigenvalues j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [a]
    linarith [neg_abs_le (hW.eigenvalues i)]
  have hD : D.PosDef := Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hd i))
  have hdiag : V + (a : ℂ) • (1 : Matrix I I ℂ) = D := by
    ext i j
    by_cases h : i = j <;> simp [V, D, h]
  have hWV : W = conjStarAlgAut ℂ _ U V := hW.spectral_theorem
  have hm : conjStarAlgAut ℂ _ U ((a : ℂ) • (1 : Matrix I I ℂ)) =
      (a : ℂ) • (1 : Matrix I I ℂ) := by
    simpa only [map_one] using (map_smul (conjStarAlgAut ℂ _ U) (a : ℂ) (1 : Matrix I I ℂ))
  have hshift : W + (a : ℂ) • 1 = (U : Matrix I I ℂ) * D * star (U : Matrix I I ℂ) := by
    calc
      _ = conjStarAlgAut ℂ (Matrix I I ℂ) U D := by
        rw [← hdiag, map_add, hm, ← hWV]
      _ = _ := conjStarAlgAut_apply U D
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hshift]
    exact hD.posSemidef.mul_mul_conjTranspose_same _
  · rw [hshift, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    change 0 < D.trace.re
    exact (Complex.lt_def.mp hD.trace_pos).1

/-- A positive scalar multiple of every finite Hermitian matrix is a
density matrix minus a nonnegative scalar identity. -/
theorem exists_density_shift [DecidableEq I] [Nonempty I]
    {W : Matrix I I ℂ} (hW : W.IsHermitian) :
    ∃ (ρ : Matrix I I ℂ) (c scale : ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ 0 ≤ c ∧ 0 < scale ∧
      ρ - (c : ℂ) • 1 = (scale : ℂ) • W := by
  obtain ⟨a, ha, hD, htrace⟩ := exists_positive_trace_shift hW
  let D := W + (a : ℂ) • (1 : Matrix I I ℂ)
  let scale := D.trace.re⁻¹
  have hs : 0 < scale := inv_pos.mpr htrace
  have hr : (D.trace.re : ℂ) = D.trace := by
    apply Complex.ext
    · simp
    · change 0 = D.trace.im
      exact (Complex.le_def.mp hD.trace_nonneg).2
  refine ⟨(scale : ℂ) • D, scale * a, scale, hD.smul (Complex.zero_le_real.mpr hs.le), ?_,
    mul_nonneg hs.le ha, hs, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, show (scale : ℂ) = ((D.trace.re : ℂ)⁻¹) by
      exact Complex.ofReal_inv D.trace.re, hr, inv_mul_cancel₀]
    rw [← hr]
    exact_mod_cast htrace.ne'
  · change (scale : ℂ) • (W + (a : ℂ) • 1) - ((scale * a : ℝ) : ℂ) • 1 = (scale : ℂ) • W
    rw [smul_add, smul_smul, Complex.ofReal_mul, add_sub_cancel_right]

/-- The positive rescaling in the density-shift representation preserves
the sign of each trace expectation. -/
theorem density_shift_detects_iff [DecidableEq I] {W ρ X : Matrix I I ℂ}
    {c scale : ℝ} (hs : 0 < scale) (h : ρ - (c : ℂ) • 1 = (scale : ℂ) • W) :
    ((ρ - (c : ℂ) • 1) * X).trace.re < 0 ↔ (W * X).trace.re < 0 := by
  rw [h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · intro hneg
    by_contra! hp
    exact (not_lt_of_ge (mul_nonneg hs.le hp)) hneg
  · exact mul_neg_of_pos_of_neg hs

end QatlibQuantumEntanglement.Papers.DensityShift11
