module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Gaussian Weyl correlations and orthogonal smearing

ArXiv:2407.14636v2, Eqs. (11), (24), (30). The model starts with the
stated Gaussian vacuum coefficient on real smearing data.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.QftChsh24

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Gaussian expectation of one Weyl operator in Eq. (11). -/
noncomputable def gaussian (f : E) : ℝ :=
  Real.exp (-(‖f‖ ^ 2) / 2)

/-- The Gaussian vacuum coefficient is unchanged by negating its test vector. -/
theorem gaussian_neg (f : E) : gaussian (-f) = gaussian f := by
  simp [gaussian]

variable [InnerProductSpace ℝ E]

/-- The joint Weyl coefficient in Eq. (24) has the exact inner-product
correction for the positive smearing sum. -/
theorem gaussian_add (f g : E) :
    gaussian (f + g) = gaussian f * gaussian g * Real.exp (-inner ℝ f g) := by
  unfold gaussian
  rw [← Real.exp_add, ← Real.exp_add, norm_add_sq_real]
  congr 1
  ring

/-- The negative smearing product has the opposite inner-product correction. -/
theorem gaussian_sub (f g : E) :
    gaussian (f - g) = gaussian f * gaussian g * Real.exp (inner ℝ f g) := by
  unfold gaussian
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring

/-- Orthogonal smearing data, as used for the mixed term in Eq. (30),
factor both of the Gaussian expectations in Eq. (24). -/
theorem gaussian_factor_of_orthogonal (f g : E) (h : inner ℝ f g = 0) :
    gaussian (f + g) = gaussian f * gaussian g ∧
      gaussian (f - g) = gaussian f * gaussian g := by
  constructor <;> simp [gaussian_add, gaussian_sub, h]

end QatlibQuantumEntanglement.Papers.QftChsh24
