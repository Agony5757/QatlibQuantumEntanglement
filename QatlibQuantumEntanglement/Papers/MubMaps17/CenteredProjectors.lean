module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered coefficients for mutually unbiased bases

Chruściński, Sarbicki and Wudarski, arXiv:1708.05181v3, §II,
Theorem 1 and the squared overlap estimate in Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MubMaps17

open Matrix
open scoped ComplexOrder

variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable [Fintype J] [DecidableEq J]

/-- Reconstruct an operator from real coefficients in a family of basis projectors. -/
noncomputable def combineProjectors (P : A → J → Matrix I I ℂ) (x : A → J → ℝ) :
    Matrix I I ℂ :=
  ∑ a, ∑ j, (x a j : ℂ) • P a j

omit [DecidableEq I] [DecidableEq A] [DecidableEq J] in
private theorem combineProjectors_tracePair (P : A → J → Matrix I I ℂ)
    (x : A → J → ℝ) (Y : Matrix I I ℂ) :
    (combineProjectors P x * Y).trace.re =
      ∑ a, ∑ j, x a j * (P a j * Y).trace.re := by
  simp only [combineProjectors, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]

omit [DecidableEq I] [DecidableEq A] [DecidableEq J] in
private theorem combineProjectors_tracePair_right (P : A → J → Matrix I I ℂ)
    (x : A → J → ℝ) (Y : Matrix I I ℂ) :
    (Y * combineProjectors P x).trace.re =
      ∑ a, ∑ j, x a j * (Y * P a j).trace.re := by
  simp only [combineProjectors, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]

variable (P : A → J → Matrix I I ℂ)

omit [DecidableEq I] in
/-- The projectors reconstruct every zero-sum coefficient array on each
basis, because the common cross-basis Gram entry cancels. -/
theorem combineProjectors_recovers_coefficients
    (x : A → J → ℝ) (r : ℝ) (hzero : ∀ a, ∑ j, x a j = 0)
    (hGram : ∀ a i b j, (P a i * P b j).trace.re =
      if a = b then if i = j then 1 else 0 else r)
    (b : A) (j : J) :
    (combineProjectors P x * P b j).trace.re = x b j := by
  rw [combineProjectors_tracePair]
  simp_rw [hGram]
  rw [Fintype.sum_eq_single b]
  · simp [mul_ite]
  · intro a h
    simp only [h, ite_false, ← Finset.sum_mul, hzero a, zero_mul]

omit [DecidableEq I] in
/-- Combining zero-sum coefficients with mutually unbiased basis
projectors preserves their squared Euclidean length in the trace square. -/
theorem combineProjectors_trace_square
    (x : A → J → ℝ) (r : ℝ) (hzero : ∀ a, ∑ j, x a j = 0)
    (hGram : ∀ a i b j, (P a i * P b j).trace.re =
      if a = b then if i = j then 1 else 0 else r) :
    (combineProjectors P x * combineProjectors P x).trace.re = ∑ a, ∑ j, x a j ^ 2 := by
  rw [combineProjectors_tracePair_right]
  simp only [combineProjectors_recovers_coefficients P x r hzero hGram, pow_two]

/-- The sum of squares of the centered projector overlaps is at most the
trace square of a Hermitian traceless input. The proof keeps the support
in the specified families and uses the positive residual square. -/
theorem centered_overlap_sq_sum_le (X : Matrix I I ℂ)
    (hX : X.IsHermitian) (htrace : X.trace = 0) (hP : ∀ a j, (P a j).IsHermitian)
    (hcomplete : ∀ a, ∑ j, P a j = 1) (r : ℝ)
    (hGram : ∀ a i b j, (P a i * P b j).trace.re =
      if a = b then if i = j then 1 else 0 else r) :
    ∑ a, ∑ j, (X * P a j).trace.re ^ 2 ≤ (X * X).trace.re := by
  let x a j := (X * P a j).trace.re
  let R := combineProjectors P x
  have hzero (a : A) : ∑ j, x a j = 0 := by
    dsimp only [x]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hcomplete, Matrix.mul_one,
      htrace, Complex.zero_re]
  have hRh : R.IsHermitian := by
    apply isSelfAdjoint_sum
    intro a _
    apply isSelfAdjoint_sum
    intro j _
    exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (hP a j)
  have hRR : (R * R).trace.re = ∑ a, ∑ j, x a j ^ 2 :=
    combineProjectors_trace_square P x r hzero hGram
  have hXR : (X * R).trace.re = ∑ a, ∑ j, x a j ^ 2 := by
    change (X * combineProjectors P x).trace.re = _
    rw [combineProjectors_tracePair_right]
    simp only [x, pow_two]
  have hpos : ((X - R) * (X - R)).PosSemidef := by
    simpa only [(hX.sub hRh).eq] using Matrix.posSemidef_conjTranspose_mul_self (X - R)
  have hnonneg := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, Matrix.trace_mul_comm R X,
    hXR, hRR] at hnonneg
  change (∑ a, ∑ j, x a j ^ 2) ≤ (X * X).trace.re
  linarith

omit [DecidableEq J] in
/-- Summing the matrix entries of a coefficient rotation on the left
maps the zero-sum hyperplane to itself under the source column-sum hypothesis. -/
theorem coefficientMix_sum_zero (O : Matrix J J ℝ) (x : J → ℝ) (t : ℝ)
    (hx : ∑ j, x j = 0) (hO : ∀ j, ∑ i, O i j = t) :
    ∑ i, (O *ᵥ x) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hO]
  rw [← Finset.mul_sum, hx, mul_zero]

/-- A real orthogonal mixing of the basis coefficients preserves their squared length. -/
theorem coefficientMix_sum_sq (O : Matrix J J ℝ) (x : J → ℝ) (hO : Oᵀ * O = 1) :
    ∑ i, ((O *ᵥ x) i) ^ 2 = ∑ j, x j ^ 2 := by
  simp only [pow_two]
  change (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

end QatlibQuantumEntanglement.Papers.MubMaps17
