module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
import QatlibQuantumEntanglement.Papers.EnhRealign20.CorrelationComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Centering the two-mode spin moment determinant

Griffet, Haas and Cerf, arXiv:2305.02227v2, Eq. (9) and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SpinMoments23

open Matrix

variable {I : Type*} [Fintype I]

/-- Ordered covariance relative to a complex-linear expectation. -/
def covariance (expect : Matrix I I ℂ →ₗ[ℂ] ℂ) (X Y : Matrix I I ℂ) : ℂ :=
  expect (X * Y) - expect X * expect Y

/-- The three-by-three moment matrix in Eq. (9). -/
def momentMatrix (expect : Matrix I I ℂ →ₗ[ℂ] ℂ) (a b : Matrix I I ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, expect a, expect bᴴ;
    expect aᴴ, expect (aᴴ * a), expect (aᴴ * bᴴ);
    expect b, expect (a * b), expect (bᴴ * b)]

/-- Centering the first row and column yields the two-by-two covariance
determinant of Eq. (A1). -/
theorem momentMatrix_det (expect : Matrix I I ℂ →ₗ[ℂ] ℂ) (a b : Matrix I I ℂ) :
    (momentMatrix expect a b).det =
      covariance expect aᴴ a * covariance expect bᴴ b -
        covariance expect aᴴ bᴴ * covariance expect a b := by
  rw [Matrix.det_fin_three]
  simp [momentMatrix, covariance]
  ring

/-- The annihilation operator defined from position and momentum,
with the source normalization. -/
noncomputable def annihilation (x p : Matrix I I ℂ) : Matrix I I ℂ :=
  (↑((Real.sqrt 2)⁻¹) : ℂ) • (x + Complex.I • p)

/-- The cross covariance of the two annihilation operators expands into
cross covariances of the two pairs of quadratures. -/
theorem covariance_annihilation (expect : Matrix I I ℂ →ₗ[ℂ] ℂ)
    (x₁ p₁ x₂ p₂ : Matrix I I ℂ) :
    covariance expect (annihilation x₁ p₁) (annihilation x₂ p₂) =
      (covariance expect x₁ x₂ + Complex.I * covariance expect x₁ p₂ +
        Complex.I * covariance expect p₁ x₂ - covariance expect p₁ p₂) / 2 := by
  let s : ℂ := (↑((Real.sqrt 2)⁻¹) : ℂ)
  have hs : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [← Complex.ofReal_pow]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  change covariance expect (s • (x₁ + Complex.I • p₁)) (s • (x₂ + Complex.I • p₂)) = _
  calc
    _ = s ^ 2 * (covariance expect x₁ x₂ + Complex.I * covariance expect x₁ p₂ +
        Complex.I * covariance expect p₁ x₂ - covariance expect p₁ p₂) := by
      simp only [covariance, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        map_add, map_smul, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
      ring
    _ = _ := by rw [hs]; ring

/-- The normalized cross determinant bounds every Duan expression with
a positive squared scaling parameter. -/
theorem duan_nonneg_of_centered_moment {a b cross mixed : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 ≤ a * b - cross ^ 2 - mixed ^ 2) {s : ℝ} (hs : 0 < s) :
    0 ≤ s * a + b / s + 2 * cross ∧ 0 ≤ s * a + b / s - 2 * cross := by
  have hmin := QatlibQuantumEntanglement.Papers.EnhRealign20.limitingWitness_scalar_min ha hb
  have hopt := hmin.2 ⟨s, hs, rfl⟩
  have hroot : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hcross : |cross| ≤ Real.sqrt a * Real.sqrt b := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, hroot]
    nlinarith [sq_nonneg mixed]
  rcases abs_le.mp hcross with ⟨hleft, hright⟩
  constructor <;> linarith

/-- Appendix B's two-mode squeezed-vacuum moment value is strictly
negative at every nonzero squeezing coefficient in the unit interval. -/
theorem squeezed_moment_det {l : ℝ} (hl : 0 < l) (hl₁ : l < 1) :
    let n := l ^ 2 / (1 - l ^ 2)
    let k := l / (1 - l ^ 2)
    (Matrix.det !![(1 : ℝ), 0, 0; 0, n, k; 0, k, n]) =
      -l ^ 2 / (1 - l ^ 2) ∧ -l ^ 2 / (1 - l ^ 2) < 0 := by
  have hden : 0 < 1 - l ^ 2 := by nlinarith
  constructor
  · simp [Matrix.det_fin_three]
    field_simp
    ring
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hl)) hden

end QatlibQuantumEntanglement.Papers.SpinMoments23
