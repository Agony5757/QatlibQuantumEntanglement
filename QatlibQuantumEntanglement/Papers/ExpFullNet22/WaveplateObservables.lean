module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Waveplate observables of the bilocal full-network-nonlocality experiment

ArXiv:2201.06361v2, Methods: the half-wave plate angles `22.5°, 0°, 11.25°, -11.25°`
and the ideal witness value `5 / √2 ≈ 3.5355 > 3`.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpFullNet22

open Matrix

/-- Bloch observable `cos (2φ) σz + sin (2φ) σx` where `φ = 2θ` is the polarization rotation angle
for a half-wave plate rotated by `θ`. -/
noncomputable def polObservable (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * φ), Real.sin (2 * φ); Real.sin (2 * φ), -Real.cos (2 * φ)]

/-- Pauli `σx`. -/
noncomputable def sigmaX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Pauli `σz`. -/
noncomputable def sigmaZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- A half-wave plate at `θ = 22.5°` (`φ = 2θ = π/4`) measures `σx`. -/
theorem polObservable_pi_div_four : polObservable (Real.pi / 4) = sigmaX := by
  have h : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polObservable, sigmaX, h, Real.cos_pi_div_two, Real.sin_pi_div_two, Matrix.of_apply]

/-- A half-wave plate at `θ = 0°` (`φ = 0`) measures `σz`. -/
theorem polObservable_zero : polObservable 0 = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [polObservable, sigmaZ, Matrix.of_apply]

/-- Rationalization identity `(√2)⁻¹ = √2 / 2`. -/
theorem inv_sqrt_two : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- A half-wave plate at `θ = 11.25°` (`φ = 2θ = π/8`) measures `(σz + σx) / √2`. -/
theorem polObservable_pi_div_eight :
    polObservable (Real.pi / 8) = (1 / Real.sqrt 2) • !![(1 : ℝ), 1; 1, -1] := by
  have h : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polObservable, h, Real.cos_pi_div_four, Real.sin_pi_div_four, inv_sqrt_two]

/-- A half-wave plate at `θ = -11.25°` (`φ = 2θ = -π/8`) measures `(σz - σx) / √2`. -/
theorem polObservable_neg_pi_div_eight :
    polObservable (-(Real.pi / 8)) = (1 / Real.sqrt 2) • !![(1 : ℝ), -1; -1, -1] := by
  have h : (2 : ℝ) * (-(Real.pi / 8)) = -(Real.pi / 4) := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polObservable, h, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_neg,
      Real.sin_neg, inv_sqrt_two]

/-- The ideal witness value `5 / √2 ≈ 3.5355` exceeds the full-network bound `3`. -/
theorem five_div_sqrt_two_gt_three : 3 < 5 / Real.sqrt 2 := by
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

end QatlibQuantumEntanglement.Papers.ExpFullNet22
