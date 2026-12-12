module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The affine sufficient condition for positivity

arXiv:2308.07019v6, §2.2, Theorem 1 and Eqs. (11)–(16).
The affine bound puts the Hermitian output inside the trace and
purity condition from Mehta's lemma.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AffRealign23

open Matrix Unitary
open scoped ComplexOrder InnerProductSpace

variable {I : Type*} [Fintype I]

private theorem trace_mul_self_eq_sum_eigenvalue_squares [DecidableEq I]
    {Y : Matrix I I ℂ} (hY : Y.IsHermitian) :
    (Y * Y).trace.re = ∑ i, hY.eigenvalues i ^ 2 := by
  let U := hY.eigenvectorUnitary
  let M := Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ))
  have hdiag : Y = conjStarAlgAut ℂ _ U M := hY.spectral_theorem
  have hM : Y * Y = conjStarAlgAut ℂ _ U (M * M) := by
    rw [map_mul, ← hdiag]
  rw [hM, conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  change (∑ i, (hY.eigenvalues i : ℂ) * (hY.eigenvalues i : ℂ)).re = _
  simp [← Complex.ofReal_mul, pow_two]

/-- Mehta's trace-and-purity condition implies positivity on a Hermitian
matrix with nonnegative trace. -/
theorem posSemidef_of_trace_purity [DecidableEq I] {Y : Matrix I I ℂ}
    (hY : Y.IsHermitian) (htrace : 0 ≤ Y.trace.re)
    (hpurity : ((Fintype.card I : ℝ) - 1) * (Y * Y).trace.re ≤ Y.trace.re ^ 2) :
    Y.PosSemidef := by
  rw [hY.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hY.eigenvalues i
  by_contra! hi
  let rest := Finset.univ.erase i
  have hsum : (∑ j ∈ rest, hY.eigenvalues j) + hY.eigenvalues i = Y.trace.re := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hY.trace_eq_sum_eigenvalues]
    simp
  have hlarge : Y.trace.re < ∑ j ∈ rest, hY.eigenvalues j := by linarith
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq rest (fun _ => (1 : ℝ)) hY.eigenvalues
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
  have hcard : (rest.card : ℝ) = (Fintype.card I : ℝ) - 1 :=
    Finset.cast_card_erase_of_mem (Finset.mem_univ i)
  have hrest : (∑ j ∈ rest, hY.eigenvalues j ^ 2) ≤ ∑ j, hY.eigenvalues j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => sq_nonneg _)
  have hbound := hsq.trans (mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _))
  rw [hcard, ← trace_mul_self_eq_sum_eigenvalue_squares hY] at hbound
  nlinarith [hbound.trans hpurity]

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The affine norm estimate in Eqs. (14)–(16), with `radius` the
input Bloch radius and `scale` the square root of output dimension
minus one. -/
theorem affine_norm_le {x₀ R radius scale : ℝ} (hx₀ : 0 ≤ x₀) (hscale : 0 ≤ scale)
    (x s : EuclideanSpace ℝ U) (t : EuclideanSpace ℝ V)
    (L : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ V)
    (hx : ‖x‖ ≤ x₀ * radius)
    (hR : scale * (‖t‖ + radius * ‖L‖) + radius * ‖s‖ ≤ R) :
    scale * ‖x₀ • t + L x‖ ≤ R * x₀ + ⟪s, x⟫_ℝ := by
  have hdot : -(‖s‖ * (x₀ * radius)) ≤ ⟪s, x⟫_ℝ :=
    neg_le_of_abs_le ((abs_real_inner_le_norm s x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg s)))
  have hvec : ‖x₀ • t + L x‖ ≤ x₀ * (‖t‖ + radius * ‖L‖) := by
    calc
      _ ≤ ‖x₀ • t‖ + ‖L x‖ := norm_add_le _ _
      _ ≤ x₀ * ‖t‖ + ‖L‖ * (x₀ * radius) := by
        rw [norm_smul, Real.norm_of_nonneg hx₀]
        exact add_le_add_right ((L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg L))) _
      _ = _ := by ring
  have hsum := mul_le_mul_of_nonneg_right hR hx₀
  calc
    _ ≤ scale * (x₀ * (‖t‖ + radius * ‖L‖)) := mul_le_mul_of_nonneg_left hvec hscale
    _ = (scale * (‖t‖ + radius * ‖L‖) + radius * ‖s‖) * x₀ - ‖s‖ * (x₀ * radius) := by ring
    _ ≤ _ := by linarith

/-- The affine sufficient bound implies positivity of each Hermitian
output with the trace and purity coordinates of the source. -/
theorem affine_output_posSemidef [DecidableEq I] {Y : Matrix I I ℂ} (hY : Y.IsHermitian)
    (hd : 1 ≤ Fintype.card I) {x₀ R radius : ℝ} (hx₀ : 0 ≤ x₀)
    (x s : EuclideanSpace ℝ U) (t : EuclideanSpace ℝ V)
    (L : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ V)
    (hx : ‖x‖ ≤ x₀ * radius)
    (hR : Real.sqrt ((Fintype.card I : ℝ) - 1) * (‖t‖ + radius * ‖L‖) + radius * ‖s‖ ≤ R)
    (htrace : Y.trace.re = Real.sqrt (Fintype.card I : ℝ) * (R * x₀ + ⟪s, x⟫_ℝ))
    (htrsq : (Y * Y).trace.re = (R * x₀ + ⟪s, x⟫_ℝ) ^ 2 + ‖x₀ • t + L x‖ ^ 2) :
    Y.PosSemidef := by
  have hd₁ : 0 ≤ (Fintype.card I : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  let y₀ := R * x₀ + ⟪s, x⟫_ℝ
  let y := x₀ • t + L x
  have hn : Real.sqrt ((Fintype.card I : ℝ) - 1) * ‖y‖ ≤ y₀ :=
    affine_norm_le hx₀ (Real.sqrt_nonneg _) x s t L hx hR
  have hnonneg : 0 ≤ y₀ := (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans hn
  apply posSemidef_of_trace_purity hY
  · rw [htrace]
    exact mul_nonneg (Real.sqrt_nonneg _) hnonneg
  · have hp := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y)) hn 2
    rw [mul_pow, Real.sq_sqrt hd₁] at hp
    change (Y * Y).trace.re = y₀ ^ 2 + ‖y‖ ^ 2 at htrsq
    rw [htrace, htrsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    change ((Fintype.card I : ℝ) - 1) * (y₀ ^ 2 + ‖y‖ ^ 2) ≤ (Fintype.card I : ℝ) * y₀ ^ 2
    nlinarith

end QatlibQuantumEntanglement.Papers.AffRealign23
