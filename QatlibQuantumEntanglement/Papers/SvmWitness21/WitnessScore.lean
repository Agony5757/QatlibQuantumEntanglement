module

public import QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear feature scores and white-noise tolerance

Greenwood, Wu, Zhu, Kirby and Qian, arXiv:2107.02301v3,
§§II–III, Eqs. (2)–(3), (6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SvmWitness21

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation

variable {I K : Type*} [Fintype I] [Fintype K]

/-- The operator built from the trained coefficients and the finite
observable list. The intercept corresponds to an identity observable. -/
noncomputable def witnessOperator (c : K → ℝ) (O : K → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, (c k : ℂ) • O k

/-- Evaluating the linear classifier is equivalent to tracing its witness operator. -/
theorem witnessOperator_trace (c : K → ℝ) (O : K → Matrix I I ℂ) (ρ : Matrix I I ℂ) :
    (witnessOperator c O * ρ).trace.re = ∑ k, c k * (O k * ρ).trace.re := by
  simp only [witnessOperator, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]

/-- Validation on every normalized product input gives nonnegative score
on every finite mixture of product projectors. -/
theorem witnessOperator_nonnegative_on_mixture
    {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]
    (c : K → ℝ) (O : K → Matrix (A × B) (A × B) ℂ)
    (hval : ∀ a : EuclideanSpace ℂ A, ∀ b : EuclideanSpace ℂ B,
      ‖a‖ = 1 → ‖b‖ = 1 → 0 ≤ productExpectation (witnessOperator c O) a b)
    (p : S → ℝ) (a : S → EuclideanSpace ℂ A) (b : S → EuclideanSpace ℂ B)
    (hp : ∀ s, 0 ≤ p s) (ha : ∀ s, ‖a s‖ = 1) (hb : ∀ s, ‖b s‖ = 1) :
    0 ≤ (witnessOperator c O *
      (∑ s, (p s : ℂ) • pureState (prodVec (WithLp.ofLp (a s)) (WithLp.ofLp (b s))))).trace.re := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_nonneg fun s _ => mul_nonneg (hp s) ?_
  rw [← productExpectation_trace]
  exact hval (a s) (b s) (ha s) (hb s)

variable [DecidableEq I]

/-- The mixture in Eq. (6) with white-noise weight p. -/
noncomputable def whiteNoiseBlend (ρ : Matrix I I ℂ) (p : ℝ) : Matrix I I ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / (Fintype.card I : ℝ) : ℝ) : ℂ) • 1

/-- When the target is detected and the maximally mixed score is
nonnegative, the threshold is determined exactly by the two endpoint scores. -/
theorem whiteNoiseBlend_detected_iff {W ρ : Matrix I I ℂ}
    (hρ : (W * ρ).trace.re < 0) (hW : 0 ≤ W.trace.re / (Fintype.card I : ℝ))
    (p : ℝ) :
    (W * whiteNoiseBlend ρ p).trace.re < 0 ↔
      p < -(W * ρ).trace.re / (W.trace.re / (Fintype.card I : ℝ) - (W * ρ).trace.re) := by
  let r := (W * ρ).trace.re
  let s := W.trace.re / (Fintype.card I : ℝ)
  have hd : 0 < s - r := sub_pos.mpr (lt_of_lt_of_le hρ hW)
  rw [lt_div_iff₀ hd]
  simp only [whiteNoiseBlend, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  have hscore : (1 - p) * r + p / (Fintype.card I : ℝ) * W.trace.re = (1 - p) * r + p * s := by
    dsimp [s]
    ring
  change (1 - p) * r + p / (Fintype.card I : ℝ) * W.trace.re < 0 ↔ p * (s - r) < -r
  rw [hscore]
  constructor <;> intro h <;> nlinarith

end QatlibQuantumEntanglement.Papers.SvmWitness21
