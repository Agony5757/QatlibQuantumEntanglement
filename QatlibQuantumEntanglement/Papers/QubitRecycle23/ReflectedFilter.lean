module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflected-photon PPT and qubit-recycling arithmetic

ArXiv:2307.05702v1, Proposition 1 and §§IV–V. Exact partial-transpose eigenvalues,
accepted-outcome accounting and reported survival-rate comparisons are included.
The full POVM operators, optimization and synchronization simulation remain open.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QubitRecycle23

/-- The partial-transpose eigenvalue that certifies entanglement of doubly reflected photons. -/
noncomputable def reflectedEigenvalue1 (α β γ : ℝ) : ℝ := -α * β * (γ - 1) ^ 2 / 2

/-- Equivalent printed form using `(1-γ)²`. -/
theorem reflectedEigenvalue1_eq (α β γ : ℝ) :
    reflectedEigenvalue1 α β γ = -α * β * (1 - γ) ^ 2 / 2 := by
  unfold reflectedEigenvalue1
  ring

/-- The certifying eigenvalue is strictly negative under the stated nonzero conditions. -/
theorem reflectedEigenvalue1_neg {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : γ ≠ 1) :
    reflectedEigenvalue1 α β γ < 0 := by
  have hg : 0 < (γ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hγ)
  have hp : 0 < α * β * (γ - 1) ^ 2 := mul_pos (mul_pos hα hβ) hg
  unfold reflectedEigenvalue1
  nlinarith [hp]

/-- The second printed eigenvalue. -/
noncomputable def reflectedEigenvalue2 (_α β γ : ℝ) : ℝ := β ^ 2 * (γ - 1) ^ 2 / 2

/-- The third printed eigenvalue. -/
noncomputable def reflectedEigenvalue3 (α _β γ : ℝ) : ℝ := α ^ 2 * (1 + γ ^ 2) / 2

/-- The fourth printed eigenvalue. -/
noncomputable def reflectedEigenvalue4 (α β γ : ℝ) : ℝ := α * β * (1 - γ ^ 2) / 2

/-- Eigenvalues two and three are nonnegative on the physical parameter cube. -/
theorem reflectedEigenvalue23_nonneg (α β γ : ℝ) :
    0 ≤ reflectedEigenvalue2 α β γ ∧ 0 ≤ reflectedEigenvalue3 α β γ := by
  unfold reflectedEigenvalue2 reflectedEigenvalue3
  constructor <;> positivity

/-- The fourth eigenvalue is strictly positive for nonzero filters and γ<1. -/
theorem reflectedEigenvalue4_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : 0 < reflectedEigenvalue4 α β γ := by
  have hg : 0 < 1 - γ ^ 2 := by nlinarith [sq_nonneg γ]
  unfold reflectedEigenvalue4
  have := mul_pos (mul_pos hα hβ) hg
  positivity

/-- Product of the two off-diagonal-block eigenvalues in Eq. (6). -/
noncomputable def reflectedMinorDeterminant (α β γ : ℝ) : ℝ :=
  reflectedEigenvalue1 α β γ * reflectedEigenvalue4 α β γ

/-- The negative determinant supplies the exact PPT entanglement certificate. -/
theorem reflectedMinorDeterminant_neg {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : reflectedMinorDeterminant α β γ < 0 := by
  unfold reflectedMinorDeterminant
  have h1 := reflectedEigenvalue1_neg hα hβ (by linarith : γ ≠ 1)
  have h4 := reflectedEigenvalue4_pos hα hβ hγ0 hγ1
  exact mul_neg_of_neg_of_pos h1 h4

/-- Sum of the four accepted full-filtering outcomes in Eq. (7). -/
noncomputable def fullSurvival (p11 p10 p01 p00 : ℝ) : ℝ := p11 + p10 + p01 + p00

/-- Full-filtering survival is the sum of its four branches. -/
theorem fullSurvival_eq (p11 p10 p01 p00 : ℝ) :
    fullSurvival p11 p10 p01 p00 = p11 + p10 + p01 + p00 := by rfl

/-- Nonnegative full-filtering branches give nonnegative survival. -/
theorem fullSurvival_nonneg {p11 p10 p01 p00 : ℝ} (h11 : 0 ≤ p11) (h10 : 0 ≤ p10)
    (h01 : 0 ≤ p01) (h00 : 0 ≤ p00) : 0 ≤ fullSurvival p11 p10 p01 p00 := by
  unfold fullSurvival
  positivity

/-- Sum of the two accepted partial-filtering outcomes in Eq. (10). -/
noncomputable def partialSurvival (p10 p01 : ℝ) : ℝ := p10 + p01

/-- Nonnegative partial-filtering branches give nonnegative survival. -/
theorem partialSurvival_nonneg {p10 p01 : ℝ} (h10 : 0 ≤ p10) (h01 : 0 ≤ p01) :
    0 ≤ partialSurvival p10 p01 := by
  unfold partialSurvival
  positivity

/-- Reported full-filtering gain range 20.8%–31.2%, represented exactly. -/
theorem reportedFullGain_range :
    (0 : ℝ) < 104 / 5 ∧ 104 / 5 < 156 / 5 := by
  refine ⟨by norm_num, by norm_num⟩

/-- Reported partial-filtering gain range 20.5%–25.0%, represented exactly. -/
theorem reportedPartialGain_range :
    (0 : ℝ) < 41 / 2 ∧ 41 / 2 < 25 := by
  refine ⟨by norm_num, by norm_num⟩

/-- Partial filtering has the higher reported maxima at both fidelity thresholds. -/
theorem reportedSurvivalMaxima :
    (561 : ℝ) / 10 < 749 / 10 ∧ (281 : ℝ) / 5 < 75 := by
  refine ⟨by norm_num, by norm_num⟩

/-- The doubly reflected full-filter branch alone retains the reported positive gains. -/
theorem doublyReflectedGain :
    (0 : ℝ) < 303 / 50 ∧ 0 < 156 / 25 := by
  refine ⟨by norm_num, by norm_num⟩

end QatlibQuantumEntanglement.Papers.QubitRecycle23
