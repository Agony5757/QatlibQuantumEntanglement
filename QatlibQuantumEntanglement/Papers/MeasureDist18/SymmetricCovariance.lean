module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric two-mode Gaussian covariance formulas

ArXiv:1811.10822v1, Eqs. (2)–(5): the partially transposed symplectic spectrum
specializes to a particularly simple discriminant for symmetric states.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MeasureDist18

/-- The invariant `det M + det N - 2 det C` after partial transpose. -/
def ptDelta (m n c₁ c₂ : ℝ) : ℝ := m ^ 2 + n ^ 2 - 2 * c₁ * c₂

/-- Determinant of the symmetric standard-form covariance matrix. -/
def symmetricDet (m c : ℝ) : ℝ := (m ^ 2 - c ^ 2) ^ 2

/-- Discriminant in the quadratic equation for squared symplectic eigenvalues. -/
def ptDiscriminant (delta det : ℝ) : ℝ := delta ^ 2 - 4 * det

/-- Smaller squared symplectic eigenvalue of the partial transpose. -/
noncomputable def nuMinusSq (delta det : ℝ) : ℝ :=
  (delta - Real.sqrt (ptDiscriminant delta det)) / 2

/-- The symmetric invariant is twice the local-variance/correlation difference. -/
theorem ptDelta_symmetric (m c : ℝ) : ptDelta m m c c = 2 * (m ^ 2 - c ^ 2) := by
  unfold ptDelta
  ring

/-- The two branches of the symplectic quadratic coincide for a symmetric state. -/
theorem symmetric_ptDiscriminant (m c : ℝ) :
    ptDiscriminant (ptDelta m m c c) (symmetricDet m c) = 0 := by
  unfold ptDiscriminant ptDelta symmetricDet
  ring

/-- The smaller squared partial-transpose eigenvalue has the stated closed form. -/
theorem symmetric_nuMinusSq (m c : ℝ) :
    nuMinusSq (ptDelta m m c c) (symmetricDet m c) = m ^ 2 - c ^ 2 := by
  unfold nuMinusSq
  rw [symmetric_ptDiscriminant]
  simp [ptDelta]
  ring

/-- Physical covariance parameters make the smaller squared eigenvalue nonnegative. -/
theorem symmetric_nuMinusSq_nonneg {m c : ℝ} (h : c ^ 2 ≤ m ^ 2) :
    0 ≤ nuMinusSq (ptDelta m m c c) (symmetricDet m c) := by
  rw [symmetric_nuMinusSq]
  exact sub_nonneg.mpr h

/-- The determinant is the square of the common squared symplectic eigenvalue. -/
theorem symmetricDet_eq_nuMinusSq_sq (m c : ℝ) :
    symmetricDet m c =
      (nuMinusSq (ptDelta m m c c) (symmetricDet m c)) ^ 2 := by
  rw [symmetric_nuMinusSq]
  rfl

end QatlibQuantumEntanglement.Papers.MeasureDist18
