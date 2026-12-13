module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

/-!
# Finite hidden-variable averaging for general Bell functionals

Loubenets, arXiv:1612.01499v4, Eqs. (9)–(12), (15), and the signed
local quasi-hidden-variable model underlying the analytical bound.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiUpper16

variable {H S : Type*} [Fintype H] [Fintype S]

/-- Each deterministic response table selects a real payoff for every joint setting. -/
def localValue (payoff : H → S → ℝ) (h : H) : ℝ :=
  ∑ s, payoff h s

/-- A possibly signed weighting of deterministic values. -/
def value (w : H → ℝ) (payoff : H → S → ℝ) : ℝ :=
  ∑ h, w h * localValue payoff h

/-- Finite total variation of the signed weights. -/
noncomputable def totalVariation (w : H → ℝ) : ℝ := ∑ h, |w h|

/-- If each deterministic assignment lies in the source's lower and
upper bounds then each nonnegative normalized local mixture does as well. -/
theorem local_interval (w : H → ℝ) (payoff : H → S → ℝ) (L U : ℝ)
    (hw : ∀ h, 0 ≤ w h) (hn : ∑ h, w h = 1)
    (hL : ∀ h, L ≤ localValue payoff h) (hU : ∀ h, localValue payoff h ≤ U) :
    L ≤ value w payoff ∧ value w payoff ≤ U := by
  unfold value
  constructor
  · calc
      L = ∑ h, w h * L := by rw [← Finset.sum_mul, hn, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hL h) (hw h)
  · calc
      _ ≤ ∑ h, w h * U := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hU h) (hw h)
      _ = U := by rw [← Finset.sum_mul, hn, one_mul]

/-- An absolute deterministic bound increases by at most the total
variation in a finite signed local representation. -/
theorem signed_value_abs_le (w : H → ℝ) (payoff : H → S → ℝ) (B : ℝ)
    (h : ∀ k, |localValue payoff k| ≤ B) :
    |value w payoff| ≤ totalVariation w * B := by
  unfold value totalVariation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

/-- The usual local case has variation one. -/
theorem totalVariation_eq_one (w : H → ℝ) (hw : ∀ h, 0 ≤ w h) (hn : ∑ h, w h = 1) :
    totalVariation w = 1 := by
  simp only [totalVariation, abs_of_nonneg (hw _), hn]

end QatlibQuantumEntanglement.Papers.MultiUpper16
