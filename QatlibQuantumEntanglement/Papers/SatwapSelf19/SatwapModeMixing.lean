module

public import QatlibQuantumEntanglement.Papers.MaxEntMub18.FourierGramSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exactly unitary two-setting SATWAP mode mixing

ArXiv:1909.12722v2, Appendix A, Eqs. (A2), (A4) and (A6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SatwapSelf19

open Matrix Complex

/-- The source coefficient at angle t, where t = πk/(2d). -/
noncomputable def coefficient (t : ℝ) : ℂ :=
  ((1-I)/2) * exp ((t : ℂ) * I)

/-- The coefficient table for the two combinations in Eq. (A6).
The source ω^k equals exp(4ti) for the corresponding angle. -/
noncomputable def mixing (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![coefficient t, star (coefficient t) * (exp ((t : ℂ) * I))^4;
     star (coefficient t), coefficient t]

private theorem unit_phase (t : ℝ) :
    star (exp ((t : ℂ) * I)) * exp ((t : ℂ) * I) = 1 := by
  change (starRingEnd ℂ) (exp ((t : ℂ) * I)) * exp ((t : ℂ) * I) = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  norm_num [Complex.norm_exp]

/-- For every source mode, the two columns of the coefficient table
are orthonormal. -/
theorem mixing_isometry (t : ℝ) : (mixing t)ᴴ * mixing t = 1 := by
  let w := exp ((t : ℂ) * I)
  let a : ℂ := (1-I)/2
  have hw : star w * w = 1 := unit_phase t
  have hww : (star w)^2 * w^2 = 1 := by rw [← mul_pow, hw, one_pow]
  have ha : star a * a = 1/2 := by
    dsimp [a]
    rw [show (starRingEnd ℂ) ((1-I)/2) = (1+I)/2 by norm_num [Complex.conj_I, map_ofNat],
      div_mul_div_comm]
    calc
      _ = (1-I^2)/4 := by ring
      _ = _ := by rw [Complex.I_sq]; norm_num
  have haa : (star a)^2 + a^2 = 0 := by
    dsimp [a]
    rw [show (starRingEnd ℂ) ((1-I)/2) = (1+I)/2 by norm_num [Complex.conj_I, map_ofNat]]
    calc
      _ = (1+I^2)/2 := by ring
      _ = _ := by rw [Complex.I_sq]; norm_num
  have hdiag : star (a*w) * (a*w) = 1/2 := by
    rw [star_mul]
    calc
      _ = (star a*a)*(star w*w) := by ring
      _ = _ := by rw [ha, hw, mul_one]
  have hcross : star (a*w) * (star (a*w)*w^4) + star (star (a*w)) * (a*w) = 0 := by
    simp only [star_mul, star_star]
    calc
      _ = (star a)^2 * ((star w)^2*w^2) * w^2 + a^2*w^2 := by ring
      _ = _ := by rw [hww, mul_one, ← add_mul, haa, zero_mul]
  have hdiag₂ : star (star (a*w)*w^4) * (star (a*w)*w^4) = 1/2 := by
    have hp : (star w)^4 * w^4 = 1 := by rw [← mul_pow, hw, one_pow]
    simp only [star_mul, star_pow, star_star]
    calc
      _ = (star (a*w) * (a*w)) * ((star w)^4 * w^4) := by simp only [star_mul]; ring
      _ = _ := by rw [hdiag, hp, mul_one]
  have hcross' : star (star (a*w)*w^4) * (a*w) + star (a*w) * star (a*w) = 0 := by
    have h := congrArg (starRingEnd ℂ) hcross
    change star (_ + _) = star (0 : ℂ) at h
    simpa only [star_add, star_mul, star_star, star_zero, mul_comm] using h
  have hdiag' : (a*w) * star (a*w) = 1/2 := (mul_comm _ _).trans hdiag
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply]
  · change star (a*w) * (a*w) + star (star (a*w)) * star (a*w) = 1
    rw [star_star, hdiag, hdiag']
    norm_num
  · exact hcross
  · exact hcross'
  · change star (star (a*w)*w^4) * (star (a*w)*w^4) + star (a*w) * (a*w) = 1
    rw [hdiag₂, hdiag]
    norm_num

/-- The exact two-setting Gram sum used in the SATWAP square expansion. -/
theorem satwap_gram {I : Type*} [Fintype I] (t : ℝ) (B : Fin 2 → Matrix I I ℂ) :
    (∑ j, (MaxEntMub18.mixed (mixing t) B j)ᴴ * MaxEntMub18.mixed (mixing t) B j) =
      ∑ k, (B k)ᴴ * B k :=
  MaxEntMub18.gram_sum (mixing t) B (mixing_isometry t)

end QatlibQuantumEntanglement.Papers.SatwapSelf19
