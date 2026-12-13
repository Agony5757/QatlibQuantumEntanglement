module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite GHZ-diagonal split count

The weight budget argument of arXiv:0904.4818v1, Lemma 2,
Eqs. (13)–(15) and Theorem 3.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MultiBound09

variable {J : Type*} [Fintype J]

/-- Indices on the nondistillable side of the GHZ-diagonal criterion. -/
noncomputable def nonDistillable (Δ : ℝ) (weights : J → ℝ) : Finset J := by
  classical
  exact Finset.univ.filter fun j => Δ ≤ 2 * weights j

/-- The weight budget bounds the number of nondistillable splits. -/
theorem nonDistillable_mass_le (plusWeight minusWeight : ℝ) (weights : J → ℝ)
    (hm : 0 ≤ minusWeight) (hweights : ∀ j, 0 ≤ weights j) (hn : plusWeight + minusWeight + (∑ j, 2 * weights j) = 1) :
    (1 + ((nonDistillable (plusWeight - minusWeight) weights).card : ℝ)) * (plusWeight - minusWeight) ≤ 1 := by
  classical
  let Δ := plusWeight - minusWeight
  let S := nonDistillable Δ weights
  have hsingle : (∑ j ∈ S, Δ) ≤ ∑ j ∈ S, 2 * weights j := by
    apply Finset.sum_le_sum
    intro j hj
    exact (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun j => Δ ≤ 2 * weights j) from hj)).2
  have hsum : (∑ j ∈ S, 2 * weights j) ≤ ∑ j, 2 * weights j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => mul_nonneg (by norm_num) (hweights j))
  have hcard := hsingle.trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hcard
  change (1 + (S.card : ℝ)) * Δ ≤ 1
  rw [add_mul, one_mul]
  dsimp only [Δ] at *
  linarith

/-- When a Bell multiplier witnesses a strict violation of the
diagonal weight separation, the nondistillable count is strictly below
that multiplier minus one. -/
theorem nonDistillable_count_lt (plusWeight minusWeight M : ℝ) (weights : J → ℝ)
    (hm : 0 ≤ minusWeight) (hweights : ∀ j, 0 ≤ weights j) (hn : plusWeight + minusWeight + (∑ j, 2 * weights j) = 1)
    (hΔ : 0 < plusWeight - minusWeight) (hviol : 1 < M * (plusWeight - minusWeight)) :
    ((nonDistillable (plusWeight - minusWeight) weights).card : ℝ) + 1 < M := by
  have h := (nonDistillable_mass_le plusWeight minusWeight weights hm hweights hn).trans_lt hviol
  rw [add_comm 1] at h
  exact lt_of_mul_lt_mul_right h hΔ.le

end QatlibQuantumEntanglement.Papers.MultiBound09
