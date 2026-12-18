module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Gaussian preprocessing and loss-channel endpoints

ArXiv:1103.4500v1, Eqs. (1)–(4), mixed-state formulas and optimal unitaries.
The covariance/Fock derivative theorem and numerical optimization retain their full source scope.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LocalGauss11

/-- Determinant of the phase rotation in the optimal-Gaussian-unitary decomposition. -/
noncomputable def rotationDeterminant (theta : ℝ) : ℝ :=
  Real.cos theta * Real.cos theta - (-Real.sin theta * Real.sin theta)

theorem rotationDeterminant_eq_one (theta : ℝ) : rotationDeterminant theta = 1 := by
  have h := Real.sin_sq_add_cos_sq theta
  unfold rotationDeterminant
  nlinarith

/-- Product of the two quadrature squeezing factors. -/
noncomputable def squeezingDeterminant (r : ℝ) : ℝ := Real.exp r * Real.exp (-r)

theorem squeezingDeterminant_eq_one (r : ℝ) : squeezingDeterminant r = 1 := by
  unfold squeezingDeterminant
  rw [← Real.exp_add]
  simp

/-- c′=1−η+ηc for the lossy channel. -/
noncomputable def lossC (eta c : ℝ) : ℝ := 1 - eta + eta * c

/-- s′=ηs for the lossy channel. -/
noncomputable def lossS (eta s : ℝ) : ℝ := eta * s

theorem lossC_no_loss (c : ℝ) : lossC 1 c = c := by
  unfold lossC
  ring

theorem lossC_complete_loss (c : ℝ) : lossC 0 c = 1 := by
  unfold lossC
  ring

theorem lossS_complete_loss (s : ℝ) : lossS 0 s = 0 := by
  unfold lossS
  ring

theorem lossC_lower {eta c : ℝ} (_he0 : 0 ≤ eta) (_he1 : eta ≤ 1) (hc : 1 ≤ c) :
    1 ≤ lossC eta c := by
  unfold lossC
  nlinarith [mul_nonneg _he0 (by linarith : 0 ≤ c - 1)]

theorem lossC_upper {eta c : ℝ} (_he0 : 0 ≤ eta) (_he1 : eta ≤ 1) (hc : 1 ≤ c) :
    lossC eta c ≤ c := by
  unfold lossC
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - eta) (by linarith : 0 ≤ c - 1)]

theorem lossS_bounds {eta s : ℝ} (_he0 : 0 ≤ eta) (_he1 : eta ≤ 1) (hs : 0 ≤ s) :
    0 ≤ lossS eta s ∧ lossS eta s ≤ s := by
  constructor
  · exact mul_nonneg _he0 hs
  · unfold lossS
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - eta) hs]

/-- Eq. (4): the success normalizer is the sum of the four Wigner coefficients. -/
noncomputable def fourGaussianSuccess (p1 p2 p3 p4 : ℝ) : ℝ := p1 + p2 + p3 + p4

theorem fourGaussianSuccess_first (p2 p3 p4 : ℝ) :
    fourGaussianSuccess 1 p2 p3 p4 = 1 + p2 + p3 + p4 := by
  unfold fourGaussianSuccess
  ring

/-- The teleportation-fidelity mixture following Eq. (4). -/
noncomputable def teleportationFidelity (p1 f1 p2 f2 p3 f3 p4 f4 : ℝ) : ℝ :=
  (p1 * f1 + p2 * f2 + p3 * f3 + p4 * f4) / fourGaussianSuccess p1 p2 p3 p4

theorem teleportationFidelity_single (f : ℝ) :
    teleportationFidelity 1 f 0 0 0 0 0 0 = f := by
  norm_num [teleportationFidelity, fourGaussianSuccess]

/-- Exact comparisons between the printed pure-state numerical values. -/
theorem reported_pure_improvement :
    (0.0000015645 : ℝ) < 0.0000035029 ∧ (0.1352 : ℝ) < 1.5278 := by
  norm_num

end QatlibQuantumEntanglement.Papers.LocalGauss11
