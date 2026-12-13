module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite XOR phase polynomial and trigonometric score

ArXiv:1207.1819v4, Eqs. (1), (3), (5)–(6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.XorRobust12

open Complex

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The paper's polynomial on binary input strings. -/
noncomputable def polynomial (f : (N → Bool) → ℝ) (z : N → ℂ) : ℂ :=
  ∑ x, (f x : ℂ) * ∏ i, if x i then z i else 1

/-- The corresponding real trigonometric score. -/
noncomputable def score (f : (N → Bool) → ℝ) (t : ℝ) (θ : N → ℝ) : ℝ :=
  ∑ x, f x * Real.cos (t + ∑ i, if x i then θ i else 0)

omit [DecidableEq N] in
private theorem product_phase (x : N → Bool) (θ : N → ℝ) :
    (∏ i, if x i then exp ((θ i : ℂ) * I) else 1) =
      exp (((∑ i, if x i then θ i else 0 : ℝ) : ℂ) * I) := by
  have h (i : N) : (if x i then exp ((θ i : ℂ) * I) else 1) =
      exp (((if x i then θ i else 0 : ℝ) : ℂ) * I) := by
    cases x i <;> simp
  simp_rw [h, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

/-- Equation (5) holds for any finite set of players and any real
coefficient table. -/
theorem score_eq_real_part (f : (N → Bool) → ℝ) (t : ℝ) (θ : N → ℝ) :
    score f t θ =
      (exp ((t : ℂ) * I) * polynomial f (fun i => exp ((θ i : ℂ) * I))).re := by
  rw [score, polynomial, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [product_phase]
  have h :
      exp ((t : ℂ) * I) * ((f x : ℂ) * exp (((∑ i, if x i then θ i else 0 : ℝ) : ℂ) * I)) =
        (f x : ℂ) * exp (((t + ∑ i, if x i then θ i else 0 : ℝ) : ℂ) * I) := by
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [h, Complex.re_ofReal_mul, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

/-- Every choice of global phase is bounded by the modulus. -/
theorem score_le_modulus (f : (N → Bool) → ℝ) (t : ℝ) (θ : N → ℝ) :
    score f t θ ≤ ‖polynomial f (fun i => exp ((θ i : ℂ) * I))‖ := by
  rw [score_eq_real_part]
  have h := Complex.re_le_norm (exp ((t : ℂ) * I) *
    polynomial f (fun i => exp ((θ i : ℂ) * I)))
  simpa [norm_mul, Complex.norm_exp] using h

/-- Varying the global phase reaches the modulus of the polynomial. -/
theorem global_phase_attains (f : (N → Bool) → ℝ) (θ : N → ℝ) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi,
      score f t θ = ‖polynomial f (fun i => exp ((θ i : ℂ) * I))‖ := by
  let z := polynomial f (fun i => exp ((θ i : ℂ) * I))
  refine ⟨-arg z, ⟨by linarith [arg_le_pi z], by linarith [neg_pi_lt_arg z]⟩, ?_⟩
  rw [score_eq_real_part]
  change (exp ((↑(-arg z) : ℂ) * I) * z).re = ‖z‖
  have h : exp ((↑(-arg z) : ℂ) * I) * z = (‖z‖ : ℂ) := by
    calc
      _ = exp ((↑(-arg z) : ℂ) * I) * ((‖z‖ : ℂ) * exp ((↑(arg z) : ℂ) * I)) :=
        congrArg (fun w : ℂ => exp ((↑(-arg z) : ℂ) * I) * w)
          (norm_mul_exp_arg_mul_I z).symm
      _ = (‖z‖ : ℂ) * (exp (-((↑(arg z) : ℂ) * I)) * exp ((↑(arg z) : ℂ) * I)) := by
        rw [ofReal_neg, neg_mul]
        ring
      _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [h, ofReal_re]

end QatlibQuantumEntanglement.Papers.XorRobust12
