module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite CHSH fidelity certificate and its ideal endpoint

ArXiv:1804.01375v1, Eqs. (3)–(4). The operator gap is stated as
a positivity condition, and the resulting affine expectation is evaluated.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpRobust18

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

/-- The slope of the published operator lower bound. -/
noncomputable def slope : ℝ := (4 + 5 * Real.sqrt 2) / 16

/-- The correction on the normalized state space. -/
noncomputable def offset : ℝ := (1 + 2 * Real.sqrt 2) / 4

/-- Trace positivity transfers the operator certificate to every finite
normalized positive state. -/
theorem expectation_certificate {I : Type*} [Fintype I] [DecidableEq I]
    (ρ K W : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hn : ρ.trace = 1)
    (hgap : (K - (slope : ℂ) • W + (offset : ℂ) • 1).PosSemidef) :
    slope * (ρ * W).trace.re - offset ≤ (ρ * K).trace.re := by
  have h := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hρ hgap)).1
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hn, mul_one] at h
  linarith

/-- At the ideal CHSH endpoint, the lower line of (4) is one. -/
theorem lower_at_ideal : slope * (2 * Real.sqrt 2) - offset = 1 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  unfold slope offset
  nlinarith only [hs]

/-- At the same ideal endpoint, the upper line of (4) is also one. -/
theorem upper_at_ideal :
    (1 / 2 : ℝ) + (1 / 2) * ((2 * Real.sqrt 2 - 2) / (2 * Real.sqrt 2 - 2)) = 1 := by
  have hs : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  have hd : 2 * Real.sqrt 2 - 2 ≠ 0 := by linarith
  rw [div_self hd]
  norm_num

/-- The printed strict interval contains no fidelity at the ideal endpoint. -/
theorem printed_ideal_interval_empty (f : ℝ) :
    ¬ (slope * (2 * Real.sqrt 2) - offset ≤ f ∧
      f < (1 / 2 : ℝ) + (1 / 2) * ((2 * Real.sqrt 2 - 2) / (2 * Real.sqrt 2 - 2))) := by
  rw [lower_at_ideal, upper_at_ideal]
  exact fun h => (not_lt_of_ge h.1) h.2

end QatlibQuantumEntanglement.Papers.ExpRobust18
