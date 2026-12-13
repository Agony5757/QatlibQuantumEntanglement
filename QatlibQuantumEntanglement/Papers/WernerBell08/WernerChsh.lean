module

public import QatlibQuantumEntanglement.Papers.PhotonPair15.IdealPolarizationChsh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The planar CHSH benchmark for two-qubit Werner states

Vértesi, arXiv:0806.0096v1, Eq. (1) and the planar singlet CHSH benchmark in §I.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WernerBell08

open Matrix Real
open QatlibQuantumEntanglement.Concepts.Separability.PauliSinglet
open QatlibQuantumEntanglement.Papers.CollinsGisin03
open QatlibQuantumEntanglement.Papers.PhotonPair15
open scoped Kronecker

/-- The source's singlet and maximally mixed state interpolation. -/
noncomputable def density (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (p : ℂ) • singletProjector + ((1 - (p : ℂ)) / 4) • 1

/-- The observed probability of a pair of planar polarization outcomes. -/
noncomputable def joint (p a b : ℝ) (s t : Bool) : ℝ :=
  (density p * (polarizationEffect a s ⊗ₖ polarizationEffect b t)).trace.re

private theorem polarization_trace (a : ℝ) (s : Bool) : (polarizationEffect a s).trace = 1 := by
  simp [polarizationEffect, spinEffect, Matrix.trace, Fin.sum_univ_two, add_div,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The singlet joint probability acquires exactly the uniform 1/4
white-noise term. -/
theorem joint_eq (p a b : ℝ) (s t : Bool) :
    joint p a b s t = p * PhotonPair15.joint a b s t + (1 - p) / 4 := by
  simp only [joint, density, PhotonPair15.joint, Matrix.add_mul, Matrix.smul_mul, one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_kronecker, polarization_trace, mul_one,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  norm_num [Complex.div_re, Complex.sub_re, Complex.sub_im]

/-- Four signed outcomes remove the entire white-noise term. -/
theorem correlation_eq (p a b : ℝ) :
    joint p a b true true - joint p a b true false - joint p a b false true +
      joint p a b false false = p * PhotonPair15.correlation a b := by
  simp only [joint_eq, PhotonPair15.correlation]
  ring

/-- The source benchmark uses equally spaced ideal polarization angles. -/
noncomputable def score (p a a' b b' : ℝ) : ℝ :=
  let corr x y := joint p x y true true - joint p x y true false -
    joint p x y false true + joint p x y false false
  corr a b - corr a b' + corr a' b + corr a' b'

/-- The chosen settings attain magnitude 2√2 times the singlet weight. -/
theorem score_attained (p : ℝ) (hp : 0 ≤ p) :
    |score p 0 (π / 4) (π / 8) (3 * π / 8)| = 2 * sqrt 2 * p := by
  simp only [score, correlation_eq]
  rw [show p * PhotonPair15.correlation 0 (π / 8) -
      p * PhotonPair15.correlation 0 (3 * π / 8) +
      p * PhotonPair15.correlation (π / 4) (π / 8) +
      p * PhotonPair15.correlation (π / 4) (3 * π / 8) =
      p * PhotonPair15.score 0 (π / 4) (π / 8) (3 * π / 8) by
    unfold PhotonPair15.score
    ring, abs_mul, abs_of_nonneg hp, ideal_abs_score, mul_comm]

/-- The exhibited CHSH strategy violates two precisely above the
Werner visibility 1/√2. -/
theorem score_violation_iff (p : ℝ) (hp : 0 ≤ p) :
    2 < |score p 0 (π / 4) (π / 8) (3 * π / 8)| ↔ 1 / sqrt 2 < p := by
  rw [score_attained p hp, div_lt_iff₀ (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  constructor <;> intro h <;> linarith

end QatlibQuantumEntanglement.Papers.WernerBell08
