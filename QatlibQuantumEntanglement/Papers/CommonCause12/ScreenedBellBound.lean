module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pinching and screened Clauser–Horne scores

The finite projection formula and screened local bound of arXiv:1204.5708v1,
Eq. (36), Proposition 2 and Eq. (49).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.CommonCause12

open Matrix

variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]

/-- Nonselective conditional expectation associated with a finite
orthogonal resolution of the identity. -/
def pinch (C : H → Matrix I I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, C k * X * C k

/-- An event commuting with all projections is fixed by the pinching map. -/
theorem pinch_eq_of_commute (C : H → Matrix I I ℂ) (X : Matrix I I ℂ)
    (hS : ∑ k, C k = 1) (hC : ∀ k, C k * C k = C k)
    (hX : ∀ k, C k * X = X * C k) :
    pinch C X = X := by
  have h (k : H) : C k * X * C k = X * C k := by
    rw [hX k, Matrix.mul_assoc, hC k]
  simp only [pinch, h]
  rw [← Matrix.mul_sum, hS, mul_one]

/-- On one branch of a projection partition, the conditional
expectation leaves only that branch's compression. -/
theorem pinch_mul_branch (C : H → Matrix I I ℂ) (X : Matrix I I ℂ) (j : H)
    (hC : ∀ k, C k * C k = C k) (hortho : ∀ i k, i ≠ k → C i * C k = 0) :
    pinch C X * C j = C j * X * C j := by
  classical
  rw [pinch, Matrix.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc (C j * X), hC j]
  · intro j' _ hj'
    rw [Matrix.mul_assoc (C j' * X), hortho j' j hj', mul_zero]
  · simp

/-- The screened CH score at a single hidden label. -/
def score (a a' b b' : ℝ) : ℝ := a * b + a * b' + a' * b - a' * b' - a - b

private theorem upper (a a' b b' : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hb' : b' ∈ Set.Icc (0 : ℝ) 1) : score a a' b b' ≤ 0 := by
  have hmul (r t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * r ≤ max 0 r := by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_right hr]
      simpa using mul_le_mul_of_nonneg_right ht.2 hr
    · rw [max_eq_left hr]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hr
  have h₀ := hmul (b + b' - 1) a ha
  have h₁ := hmul (b - b') a' ha'
  have hb₀ : 0 ≤ b := hb.1
  have hb₁ : b ≤ 1 := hb.2
  have hb'₀ : 0 ≤ b' := hb'.1
  have hb'₁ : b' ≤ 1 := hb'.2
  have hsum : max 0 (b + b' - 1) + max 0 (b - b') ≤ b := by
    rcases le_total 0 (b + b' - 1) with h | h <;>
      rcases le_total 0 (b - b') with h' | h' <;>
      simp only [max_eq_right, max_eq_left, h, h'] <;> linarith
  unfold score
  linarith

/-- The two-sided inequality used pointwise in the proof of Proposition 2. -/
theorem screened_score_bounds (a a' b b' : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hb' : b' ∈ Set.Icc (0 : ℝ) 1) : -1 ≤ score a a' b b' ∧ score a a' b b' ≤ 0 := by
  have hc : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hc' : 1 - a' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha'.2], by linarith [ha'.1]⟩
  have h := upper (1 - a) (1 - a') b b' hc hc' hb hb'
  have he : score (1 - a) (1 - a') b b' = -1 - score a a' b b' := by
    unfold score
    ring
  rw [he] at h
  exact ⟨by linarith, upper a a' b b' ha ha' hb hb'⟩

/-- Normalized averaging of the screened scores preserves both
Clauser–Horne bounds in the finite branch model. -/
theorem finite_screened_bounds (w a a' b b' : H → ℝ)
    (hw : ∀ k, 0 ≤ w k) (ht : ∑ k, w k = 1)
    (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) (ha' : ∀ k, a' k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k, b k ∈ Set.Icc (0 : ℝ) 1) (hb' : ∀ k, b' k ∈ Set.Icc (0 : ℝ) 1) :
    -1 ≤ (∑ k, w k * score (a k) (a' k) (b k) (b' k)) ∧
      (∑ k, w k * score (a k) (a' k) (b k) (b' k)) ≤ 0 := by
  have h (k : H) := screened_score_bounds _ _ _ _ (ha k) (ha' k) (hb k) (hb' k)
  constructor
  · calc
      (-1 : ℝ) = ∑ k, w k * (-1) := by rw [← Finset.sum_mul, ht, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k).1 (hw k)
  · exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k) (h k).2

end QatlibQuantumEntanglement.Papers.CommonCause12
