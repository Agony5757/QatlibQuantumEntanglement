module

public import QatlibQuantumEntanglement.Papers.CollinsGisin03.ThreeSettingInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ideal polarization correlations for the photon-pair experiment

The normalization and settings in arXiv:1506.01865v2, Eqs. (1)–(3).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PhotonPair15

open Real Matrix
open QatlibQuantumEntanglement.Papers.CollinsGisin03
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open scoped Kronecker

/-- Spin effect for either output of the linear polarizer on a qubit. -/
noncomputable def polarizationEffect (θ : ℝ) (positive : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinEffect ((if positive then 1 else -1) * sin (2 * θ))
    ((if positive then 1 else -1) * cos (2 * θ))

/-- Born probability of a selected pair of detector outcomes in the
source's ideal singlet. -/
noncomputable def joint (a b : ℝ) (s t : Bool) : ℝ :=
  (singletProjector * (polarizationEffect a s ⊗ₖ polarizationEffect b t)).trace.re

/-- Signed sum of joint outcomes in Eq. (2). -/
noncomputable def correlation (a b : ℝ) : ℝ :=
  joint a b true true - joint a b true false - joint a b false true + joint a b false false

/-- The actual signed quantum outcome probabilities give the usual
doubled-angle singlet fringe for ideal linear polarization. -/
theorem correlation_eq_cos (a b : ℝ) : correlation a b = -cos (2 * (a - b)) := by
  rw [show 2 * (a - b) = 2 * a - 2 * b by ring, cos_sub]
  simp only [correlation, joint, polarizationEffect, singlet_joint, ite_true, ite_false,
    Bool.false_eq_true]
  ring

/-- Ideal four-setting CHSH with the sign pattern of Eq. (1). -/
noncomputable def score (a a' b b' : ℝ) : ℝ :=
  correlation a b - correlation a b' + correlation a' b + correlation a' b'

/-- The equally spaced ideal source settings have the exact signed
score corresponding to Tsirelson saturation. -/
theorem ideal_score : score 0 (π / 4) (π / 8) (3 * π / 8) = -2 * sqrt 2 := by
  simp only [score, correlation_eq_cos]
  have h1 : 2 * (0 - π / 8) = -(π / 4) := by ring
  have h2 : 2 * (0 - 3 * π / 8) = π / 4 - π := by ring
  have h3 : 2 * (π / 4 - π / 8) = π / 4 := by ring
  have h4 : 2 * (π / 4 - 3 * π / 8) = -(π / 4) := by ring
  rw [h1, h2, h3, h4, cos_neg, cos_sub_pi, cos_pi_div_four]
  ring

/-- The magnitude of the ideal score equals twice the square root of two. -/
theorem ideal_abs_score : |score 0 (π / 4) (π / 8) (3 * π / 8)| = 2 * sqrt 2 := by
  rw [ideal_score, show -2 * sqrt 2 = -(2 * sqrt 2) by ring, abs_neg, abs_of_nonneg]
  positivity

end QatlibQuantumEntanglement.Papers.PhotonPair15
