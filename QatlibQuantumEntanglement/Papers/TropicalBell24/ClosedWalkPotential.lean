module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Potential shifts and lower bounds for closed Bell walks

Hu et al., arXiv:2407.08783v2, §§III–IV. A finite cyclic successor
labels the closed walk whose cost is the sum of edge weights.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TropicalBell24

variable {I V : Type*} [Fintype I]

/-- Total transition weight for a finite collection of cyclic walks. -/
def cost (w : V → V → ℝ) (x : I → V) (next : I ≃ I) : ℝ :=
  ∑ i, w (x i) (x (next i))

/-- The telescoping part of a vertex-potential reweighting contributes
zero on a cyclic word, so reduced total plus the λ offset equals the
original cost. -/
theorem reduced_cost_eq (w : V → V → ℝ) (x : I → V) (next : I ≃ I)
    (p : V → ℝ) (cut : ℝ) :
    cost (fun a b => w a b + p a - p b - cut) x next =
      cost w x next - (Fintype.card I : ℝ) * cut := by
  unfold cost
  have hperm : (∑ i, p (x (next i))) = ∑ i, p (x i) :=
    Fintype.sum_equiv next _ _ fun _ => rfl
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hperm]
  ring

/-- A nonnegative reduced weight on every edge certifies λ as a lower
bound on the mean cost of every nonempty closed walk. -/
theorem mean_le_of_potential [Nonempty I]
    (w : V → V → ℝ) (x : I → V) (next : I ≃ I) (p : V → ℝ) (cut : ℝ)
    (hp : ∀ a b, 0 ≤ w a b + p a - p b - cut) :
    cut ≤ cost w x next / (Fintype.card I : ℝ) := by
  have h : 0 ≤ cost (fun a b => w a b + p a - p b - cut) x next :=
    Finset.sum_nonneg fun i _ => hp (x i) (x (next i))
  rw [reduced_cost_eq] at h
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hi).mpr
  linarith [show (Fintype.card I : ℝ) * cut = cut * Fintype.card I by ring]

/-- A cycle consisting of zero reduced-weight edges attains the
potential lower bound. -/
theorem mean_attained_of_zero [Nonempty I]
    (w : V → V → ℝ) (x : I → V) (next : I ≃ I) (p : V → ℝ) (cut : ℝ)
    (hz : ∀ i, w (x i) (x (next i)) + p (x i) - p (x (next i)) - cut = 0) :
    cost w x next / (Fintype.card I : ℝ) = cut := by
  have h : cost (fun a b => w a b + p a - p b - cut) x next = 0 := by
    simp only [cost,hz,Finset.sum_const_zero]
  rw [reduced_cost_eq] at h
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (div_eq_iff hi.ne').mpr
  linarith [show (Fintype.card I : ℝ) * cut = cut * Fintype.card I by ring]

end QatlibQuantumEntanglement.Papers.TropicalBell24
