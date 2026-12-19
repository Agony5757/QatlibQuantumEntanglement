module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact dephasing formulas and correlation endpoints for GHZ/W states

ArXiv:2511.05827v2, Eqs. (8)–(14). The analytic functions are evaluated at the special correlation
points and at time zero. Numerical amplitude-noise ESD claims are not asserted by these scalar
identities. The superposition endpoint theorems record the convention `p=0` for W and `p=1` for GHZ.
-/

@[expose] public section
namespace QatlibQuantumEntanglement.Papers.MarkovGhzW25

/-- Classical three-source covariance matrix. -/
def correlationMatrix (gamma ab ac bc : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![gamma, ab, ac; ab, gamma, bc; ac, bc, gamma]

/-- The determinant in Eq. (8). -/
def correlationDet (gamma ab ac bc : ℝ) : ℝ :=
  gamma ^ 3 - gamma * ab ^ 2 - gamma * ac ^ 2 - gamma * bc ^ 2 + 2 * ab * bc * ac

theorem correlationMatrix_det (gamma ab ac bc : ℝ) :
    (correlationMatrix gamma ab ac bc).det = correlationDet gamma ab ac bc := by
  rw [Matrix.det_fin_three]
  simp [correlationMatrix, correlationDet]; ring

theorem correlationDet_P (gamma : ℝ) : correlationDet gamma 0 0 (-gamma) = 0 := by
  unfold correlationDet
  ring

theorem correlationDet_Q (gamma : ℝ) : correlationDet gamma gamma gamma gamma = 0 := by
  unfold correlationDet
  ring

theorem correlationDet_R (gamma : ℝ) : correlationDet gamma (-gamma) (-gamma) gamma = 0 := by
  unfold correlationDet
  ring

theorem correlationDet_S (gamma : ℝ) :
    correlationDet gamma (-gamma / 2) (-gamma / 2) (-gamma / 2) = 0 := by
  unfold correlationDet
  ring

/-- GHZ tripartite negativity under dephasing, Eq. (11). -/
noncomputable def ghzNegativity (gamma ab ac bc t : ℝ) : ℝ :=
  Real.exp (-6 * gamma * t - 4 * (ab + ac + bc) * t)

theorem ghzNegativity_zero (gamma ab ac bc : ℝ) : ghzNegativity gamma ab ac bc 0 = 1 := by
  unfold ghzNegativity
  simp

theorem ghzNegativity_at_S (gamma t : ℝ) :
    ghzNegativity gamma (-gamma / 2) (-gamma / 2) (-gamma / 2) t = 1 := by
  unfold ghzNegativity
  have h : -6 * gamma * t - 4 * (-gamma / 2 + -gamma / 2 + -gamma / 2) * t = 0 := by
    ring
  rw [h, Real.exp_zero]

theorem ghzNegativity_at_Q (gamma t : ℝ) :
    ghzNegativity gamma gamma gamma gamma t = Real.exp (-18 * gamma * t) := by
  unfold ghzNegativity
  congr 1
  ring

/-- One-versus-rest W negativity under dephasing, Eq. (12). -/
noncomputable def wBipartition (gamma gij gik t : ℝ) : ℝ :=
  (2 / 3) * Real.exp (-4 * gamma * t) * Real.sqrt (Real.exp (8 * gij * t) + Real.exp (8 * gik * t))

/-- Geometric mean of the three bipartition negativities. -/
noncomputable def geometricMean3 (x y z : ℝ) : ℝ := (x * y * z) ^ (1 / 3 : ℝ)

theorem geometricMean3_same {x : ℝ} (hx : 0 ≤ x) : geometricMean3 x x x = x := by
  unfold geometricMean3
  rw [show x * x * x = x ^ 3 by ring, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
  norm_num

theorem wBipartition_zero (gij gik : ℝ) : wBipartition 0 gij gik 0 = 2 * Real.sqrt 2 / 3 := by
  unfold wBipartition
  norm_num
  ring

theorem w_initial_tripartite (gab gac gbc : ℝ) :
    geometricMean3 (wBipartition 0 gab gac 0) (wBipartition 0 gab gbc 0)
      (wBipartition 0 gac gbc 0) = 2 * Real.sqrt 2 / 3 := by
  rw [wBipartition_zero, wBipartition_zero, wBipartition_zero]
  exact geometricMean3_same (by positivity)

/-- At Q all three W bipartitions retain their initial value. -/
theorem wBipartition_at_Q (gamma t : ℝ) :
    wBipartition gamma gamma gamma t = 2 * Real.sqrt 2 / 3 := by
  have hexp : Real.exp (8 * gamma * t) = (Real.exp (4 * gamma * t)) ^ 2 := by
    rw [show 8 * gamma * t = 4 * gamma * t + 4 * gamma * t by ring, Real.exp_add]
    ring
  have hsqrt : Real.sqrt (Real.exp (8 * gamma * t) + Real.exp (8 * gamma * t)) =
      Real.sqrt 2 * Real.exp (4 * gamma * t) := by
    rw [hexp, show (Real.exp (4 * gamma * t)) ^ 2 + (Real.exp (4 * gamma * t)) ^ 2 =
      2 * (Real.exp (4 * gamma * t)) ^ 2 by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
  unfold wBipartition
  rw [hsqrt]
  calc
    2 / 3 * Real.exp (-4 * gamma * t) * (Real.sqrt 2 * Real.exp (4 * gamma * t)) =
        (2 * Real.sqrt 2 / 3) * (Real.exp (-4 * gamma * t) * Real.exp (4 * gamma * t)) := by
      ring
    _ = (2 * Real.sqrt 2 / 3) * Real.exp (-4 * gamma * t + 4 * gamma * t) := by
      rw [Real.exp_add]
    _ = 2 * Real.sqrt 2 / 3 := by
      have hz : -4 * gamma * t + 4 * gamma * t = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]

theorem w_tripartite_at_Q (gamma t : ℝ) :
    geometricMean3 (wBipartition gamma gamma gamma t) (wBipartition gamma gamma gamma t)
      (wBipartition gamma gamma gamma t) = 2 * Real.sqrt 2 / 3 := by
  rw [wBipartition_at_Q]
  exact geometricMean3_same (by positivity)

/-- Scalar coefficients in `sqrt(1−p) W + sqrt(p) GHZ`. -/
noncomputable def superpositionCoefficient (w g p : ℝ) : ℝ :=
  Real.sqrt (1 - p) * w + Real.sqrt p * g

theorem superposition_at_zero (w g : ℝ) : superpositionCoefficient w g 0 = w := by
  simp [superpositionCoefficient]

theorem superposition_at_one (w g : ℝ) : superpositionCoefficient w g 1 = g := by
  simp [superpositionCoefficient]

/-- At the printed amplitude threshold `p=.75`, the GHZ coefficient is the larger one. -/
theorem three_quarter_is_ghz_dominated :
    Real.sqrt (1 - 3 / 4 : ℝ) < Real.sqrt (3 / 4 : ℝ) := by
  apply Real.sqrt_lt_sqrt <;> norm_num

end QatlibQuantumEntanglement.Papers.MarkovGhzW25
