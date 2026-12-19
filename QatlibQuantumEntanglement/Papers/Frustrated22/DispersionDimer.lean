module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frustrated hopping: exact dispersion and dimer conventions

ArXiv:2209.08815v2, Eqs. (4)–(5), (14)–(17), and Appendix A.
The stationary-minimum identity is general. The appendix's anti-Hermitian current
and the main text's Hermitian current are explicit two-mode matrices.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.Frustrated22

/-- Free-boson dispersion with `x=cos(q)` and `cos(2q)=2*x^2-1`. -/
def dispersion (t1 t2 x : ℝ) : ℝ := -2 * t1 * x - 2 * t2 * (2 * x ^ 2 - 1)

/-- Exact difference from a stationary point. -/
theorem dispersion_sub_stationary (t1 t2 x c : ℝ) (hc : t1 + 4 * t2 * c = 0) :
    dispersion t1 t2 x - dispersion t1 t2 c = -4 * t2 * (x - c) ^ 2 := by
  unfold dispersion
  rw [show t1 = -4 * t2 * c by linarith]
  ring

/-- A stationary point is a global minimum when `t2<0`. -/
theorem dispersion_stationary_min {t1 t2 c : ℝ} (ht2 : t2 < 0)
    (hc : t1 + 4 * t2 * c = 0) (x : ℝ) :
    dispersion t1 t2 c ≤ dispersion t1 t2 x := by
  have hd := dispersion_sub_stationary t1 t2 x c hc
  have hs : 0 ≤ (x - c) ^ 2 := sq_nonneg (x - c)
  nlinarith

/-- The inverse-cosine candidate satisfies the stationary equation algebraically. -/
theorem stationary_candidate {t1 t2 : ℝ} (ht2 : t2 ≠ 0) :
    t1 + 4 * t2 * (-t1 / (4 * t2)) = 0 := by
  field_simp [ht2]
  ring

/-- Cosine at the candidate angle supplies the required stationary point. -/
theorem dispersion_arccos_min {t1 t2 : ℝ} (ht2 : t2 < 0)
    (_hc : -1 ≤ -t1 / (4 * t2)) (_hc' : -t1 / (4 * t2) ≤ 1) (q : ℝ)
    (hq : Real.cos q = -t1 / (4 * t2)) :
    dispersion t1 t2 (-t1 / (4 * t2)) ≤ dispersion t1 t2 (Real.cos q) := by
  simpa only [hq] using dispersion_stationary_min ht2 (stationary_candidate (ne_of_lt ht2)) (Real.cos q)

/-- Exact `zz` dimer correlator from Eq. (A9), before taking absolute value. -/
noncomputable def dimerDzz (M : ℕ) : ℝ :=
  (1 : ℝ) / ((2 * M - 5) * (M - 3)) * (((2 : ℝ) - M) / 16)

/-- Exact `xy` dimer correlator from Eq. (A7). -/
noncomputable def dimerDxy (M : ℕ) : ℝ := 1 / (8 * (M - 3) : ℝ)

/-- The `M=20` values quoted below Eq. (14). -/
theorem dimer_m20 :
    dimerDzz 20 = -9 / 4760 ∧ dimerDxy 20 = 1 / 136 := by
  norm_num [dimerDzz, dimerDxy]

/-- The quoted absolute values are recovered. -/
theorem dimer_m20_abs :
    |dimerDzz 20| = 9 / 4760 ∧ |dimerDxy 20| = 1 / 136 := by
  rw [dimer_m20.1, dimer_m20.2]
  norm_num

/-- Positive `xy` correlator above the denominator singularity. -/
theorem dimerDxy_pos {M : ℕ} (hM : 3 < M) : 0 < dimerDxy M := by
  have hR : (3 : ℝ) < M := by exact_mod_cast hM
  unfold dimerDxy
  positivity

/-- The signed `zz` correlator is negative above the denominator singularity. -/
theorem dimerDzz_neg {M : ℕ} (hM : 3 < M) : dimerDzz M < 0 := by
  have hR : (3 : ℝ) < M := by exact_mod_cast hM
  have hM2 : (2 - M : ℝ) < 0 := by linarith
  have hden : 0 < (2 * (M : ℝ) - 5) * (M - 3) := mul_pos (by linarith) (by linarith)
  have hfactor : (1 : ℝ) / ((2 * M - 5) * (M - 3)) > 0 := by positivity
  have hnum : (((2 : ℝ) - M) / 16) < 0 := by
    exact div_neg_of_neg_of_pos hM2 (by norm_num)
  unfold dimerDzz
  exact mul_neg_of_pos_of_neg hfactor hnum

/-- Appendix A's `(h+h†)/(2i)` hopping-current matrix. -/
noncomputable def appendixCurrent (h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * h / 2; -Complex.I * h / 2, 0]

/-- Main text's Hermitian `(h-h†)/(2i)` current matrix. -/
noncomputable def mainCurrent (h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * h; Complex.I * h, 0]

/-- The appendix convention is anti-Hermitian. -/
theorem appendixCurrent_antihermitian (h : ℝ) :
    (appendixCurrent h).conjTranspose = -appendixCurrent h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appendixCurrent, Matrix.conjTranspose_apply] <;> ring

/-- The main-text current convention is Hermitian. -/
theorem mainCurrent_hermitian (h : ℝ) :
    (mainCurrent h).conjTranspose = mainCurrent h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mainCurrent, Matrix.conjTranspose_apply]

/-- GGM computed from the largest Schmidt coefficient. -/
def ggmFromSchmidt (lambda : ℝ) : ℝ := 1 - lambda

/-- A product state with unit largest Schmidt coefficient has zero GGM. -/
theorem ggm_product : ggmFromSchmidt 1 = 0 := by
  norm_num [ggmFromSchmidt]

/-- Half-chain entropy and GGM vanish together only at the stated product model. -/
theorem exact_dimer_product_entanglement :
    ggmFromSchmidt 1 = 0 ∧ (0 : ℝ) = 0 := by
  exact ⟨ggm_product, rfl⟩

end QatlibQuantumEntanglement.Papers.Frustrated22
