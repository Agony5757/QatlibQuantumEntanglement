module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ideal rotation return probabilities in the gate-test equations

ArXiv:quant-ph/9904108v2, Eq. (1) and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GateSelf99

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A gate with eigenvalue one on one projector and phase (z) on the other. -/
noncomputable def gate (z : ℂ) (P Q : Matrix I I ℂ) : Matrix I I ℂ :=
  P + z • Q

/-- A repeated ideal gate acts by the corresponding phase power on its
second eigenspace. -/
theorem gate_power (z : ℂ) (P Q : Matrix I I ℂ)
    (hp : P * P = P) (hq : Q * Q = Q) (hpq : P * Q = 0) (hqp : Q * P = 0)
    (hcomp : P + Q = 1) (k : ℕ) :
    gate z P Q ^ k = P + z ^ k • Q := by
  induction k with
  | zero => simpa using hcomp.symm
  | succ k ih =>
    rw [pow_succ', ih, gate, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp [hp, hq, hpq, hqp, smul_smul, pow_succ]

/-- Unit phase and axis angle give precisely the trigonometric return
probability of the ideal computational basis test. -/
theorem weighted_phase_probability (θ : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (((1 + Real.cos θ) / 2 : ℝ) +
      (((1 - Real.cos θ) / 2 : ℝ) : ℂ) * z) =
    (1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 * z.re) / 2 := by
  have htrig := Real.sin_sq_add_cos_sq θ
  rw [Complex.normSq_apply] at hz
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero,
    zero_add, add_zero]
  linear_combination
    (((1 - Real.cos θ) / 2)^2) * hz - (z.re / 2) * htrig

/-- For the source's pole weights, the measured return probability of a
power of the gate has the proposed form at every integer repetition. -/
theorem repeated_return_probability (θ : ℝ) (z : ℂ) (hz : Complex.normSq z = 1)
    (P Q : Matrix I I ℂ) (hp : P * P = P) (hq : Q * Q = Q)
    (hpq : P * Q = 0) (hqp : Q * P = 0) (hcomp : P + Q = 1) (k : ℕ) (i : I)
    (hP : P i i = ((1 + Real.cos θ) / 2 : ℝ))
    (hQ : Q i i = ((1 - Real.cos θ) / 2 : ℝ)) :
    Complex.normSq ((gate z P Q ^ k) i i) =
      (1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 * (z ^ k).re) / 2 := by
  rw [gate_power z P Q hp hq hpq hqp hcomp k]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP, hQ, mul_comm (z ^ k)]
  apply weighted_phase_probability
  simp [map_pow, hz]

end QatlibQuantumEntanglement.Papers.GateSelf99
