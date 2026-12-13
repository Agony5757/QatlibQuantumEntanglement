module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The five-cycle reference event vectors

ArXiv:1812.07265v3, §IV and App. D, with the three-dimensional KCBS
realization and the primal value in Eq. (8).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ContextRobust18

noncomputable def c : ℝ := Real.cos (Real.pi / 5)
noncomputable def angle (i : Fin 5) : ℝ := 4 * Real.pi / 5 * (i.val : ℝ)

private theorem c_pos : 0 < c := by
  unfold c
  rw [Real.cos_pi_div_five]
  linarith [Real.sqrt_nonneg 5]

/-- The reference vectors for the five cyclic events. The state handle is
the third coordinate. -/
noncomputable def event (i : Fin 5) : Fin 3 → ℝ :=
  ![Real.sqrt (1 / (1+c)) * Real.cos (angle i),
    Real.sqrt (1 / (1+c)) * Real.sin (angle i), Real.sqrt (c / (1+c))]

private theorem dot_eq (i j : Fin 5) :
    (∑ k, event i k * event j k) =
      (Real.cos (angle i - angle j) + c) / (1+c) := by
  have hd : 0 < 1+c := by linarith only [c_pos]
  have h₁ : (Real.sqrt (1/(1+c)))^2 = 1/(1+c) := Real.sq_sqrt (by positivity)
  have h₂ : (Real.sqrt (c/(1+c)))^2 = c/(1+c) :=
    Real.sq_sqrt (div_nonneg c_pos.le hd.le)
  rw [Real.cos_sub, Fin.sum_univ_three]
  change (Real.sqrt (1/(1+c)) * Real.cos (angle i)) *
      (Real.sqrt (1/(1+c)) * Real.cos (angle j)) +
    (Real.sqrt (1/(1+c)) * Real.sin (angle i)) *
      (Real.sqrt (1/(1+c)) * Real.sin (angle j)) +
    Real.sqrt (c/(1+c)) * Real.sqrt (c/(1+c)) = _
  calc
    _ = (Real.sqrt (1/(1+c)))^2 *
      (Real.cos (angle i) * Real.cos (angle j) + Real.sin (angle i) * Real.sin (angle j)) +
        (Real.sqrt (c/(1+c)))^2 := by ring
    _ = _ := by rw [h₁, h₂]; ring

/-- Each reference event vector has norm one. -/
theorem event_unit (i : Fin 5) : (∑ k, event i k * event i k) = 1 := by
  have hd : 0 < 1+c := by linarith only [c_pos]
  rw [dot_eq, sub_self, Real.cos_zero, div_self (ne_of_gt hd)]

private theorem cos_step : Real.cos (4 * Real.pi / 5) = -c := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  rfl

private theorem cos_wrap : Real.cos (16 * Real.pi / 5) = -c := by
  rw [show 16 * Real.pi / 5 = -(4 * Real.pi / 5) + 2 * (2 * Real.pi) by ring]
  rw [two_mul, ← add_assoc, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_neg, cos_step]

/-- Cyclically adjacent reference vectors are orthogonal, including
the edge from the last event back to the first. -/
theorem adjacent_orthogonal (i : Fin 5) :
    (∑ k, event i k * event (i+1) k) = 0 := by
  rw [dot_eq]
  have h : angle i - angle (i+1) = -(4 * Real.pi / 5) ∨
      angle i - angle (i+1) = 16 * Real.pi / 5 := by
    fin_cases i
    all_goals norm_num [angle, Fin.add_def]
    all_goals ring_nf
    all_goals simp
  rcases h with h | h
  · rw [h, Real.cos_neg, cos_step, neg_add_cancel, zero_div]
  · rw [h, cos_wrap, neg_add_cancel, zero_div]

/-- The five squared overlaps with the unit handle give the primal
KCBS value square root of five. -/
theorem reference_value : (∑ i, (event i 2)^2) = Real.sqrt 5 := by
  have hd : 0 < 1+c := by linarith only [c_pos]
  have h : ∀ i, (event i 2)^2 = c/(1+c) := fun _ =>
    Real.sq_sqrt (div_nonneg c_pos.le hd.le)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  unfold c
  rw [Real.cos_pi_div_five]
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

end QatlibQuantumEntanglement.Papers.ContextRobust18
