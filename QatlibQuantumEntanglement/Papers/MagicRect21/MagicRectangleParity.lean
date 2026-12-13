module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# The deterministic magic-rectangle obstruction

ArXiv:2105.04044v4, Definition 7 and Eq. (11).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MagicRect21

/-- With opposite total parity requirements, two deterministic sign tables
satisfying all row and column constraints must disagree at a cell. -/
theorem rectangle_disagrees {R C : Type*} [Fintype R] [Fintype C]
    (A B : R → C → ℝ) (α : R → ℝ) (β : C → ℝ)
    (hα : ∀ i, α i * α i = 1)
    (hrow : ∀ i, ∏ j, A i j = α i)
    (hcol : ∀ j, ∏ i, B i j = β j)
    (hopp : (∏ i, α i) * (∏ j, β j) = -1) :
    ∃ i j, A i j ≠ B i j := by
  by_contra h
  push Not at h
  have heq : (∏ i, α i) = ∏ j, β j := by
    calc
      _ = ∏ i, ∏ j, A i j := by simp [hrow]
      _ = ∏ j, ∏ i, B i j := by simp_rw [h]; exact Finset.prod_comm
      _ = _ := by simp [hcol]
  rw [← heq, ← Finset.prod_mul_distrib] at hopp
  norm_num [hα] at hopp

/-- Global parity cancellation forbids a common perfect deterministic
rectangle, even before a particular question distribution is chosen. -/
theorem no_perfect_rectangle {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (α : R → ℝ) (β : C → ℝ)
    (hα : ∀ i, α i * α i = 1) (hrow : ∀ i, ∏ j, A i j = α i)
    (hopp : (∏ i, α i) * (∏ j, β j) = -1) :
    ¬ (∀ j, ∏ i, A i j = β j) := by
  intro hcol
  obtain ⟨i,j,h⟩ := rectangle_disagrees A A α β hα hrow hcol hopp
  exact h rfl

end QatlibQuantumEntanglement.Papers.MagicRect21
