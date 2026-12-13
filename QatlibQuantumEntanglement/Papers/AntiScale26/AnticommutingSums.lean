module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Squares of finite anticommuting involution sums

ArXiv:2603.15018v1, §III, the ideal Clifford relations for real signed
combinations of Bob's observables.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AntiScale26

open Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I]

/-- The square of a weighted finite combination is the sum of squared
weights times the identity when the operators are anticommuting involutions. -/
theorem weighted_square (U : K → Matrix I I ℂ) (w : K → ℝ) (t : Finset K)
    (hU : ∀ i, U i * U i = 1)
    (hanti : ∀ i j, i ≠ j → U i * U j + U j * U i = 0) :
    (∑ i ∈ t, w i • U i) * (∑ i ∈ t, w i • U i) = (∑ i ∈ t, w i ^ 2) • 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    let A := w i • U i
    let B := ∑ j ∈ t, w j • U j
    have hc : A * B + B * A = 0 := by
      simp only [A, B, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (w j) (w i), ← smul_add, hanti i j (by
        intro h
        exact hi (h ▸ hj)), smul_zero]
    have ha : A * A = w i ^ 2 • 1 := by
      simp [A, smul_smul, hU, pow_two]
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (A+B)*(A+B) = _
    calc
      _ = A*A + B*B + (A*B + B*A) := by noncomm_ring
      _ = _ := by rw [ha, show B*B = (∑ j ∈ t, w j ^ 2) • 1 from ih, hc, add_zero, add_smul]

/-- Unit squared-weight budget gives another involution. -/
theorem normalized_involution [Fintype K] (U : K → Matrix I I ℂ) (w : K → ℝ)
    (hU : ∀ i, U i * U i = 1)
    (hanti : ∀ i j, i ≠ j → U i * U j + U j * U i = 0) (hw : ∑ i, w i ^ 2 = 1) :
    (∑ i, w i • U i) * (∑ i, w i • U i) = 1 := by
  rw [weighted_square U w Finset.univ hU hanti, hw, one_smul]

end QatlibQuantumEntanglement.Papers.AntiScale26
