module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite anticorrelation constraints from antipodal colourings

ArXiv:1307.6839v4, Eq. (2), §III and Lemma 1, finite path model.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BlochColor13

/-- Different colours on the two end points force a colour change
on at least one intervening edge. -/
theorem exists_change (n : ℕ) (c : ℕ → Bool) (h : c 0 ≠ c n) :
    ∃ i < n, c i ≠ c (i+1) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases he : c 0 = c n
    · exact ⟨n,Nat.lt_succ_self n,fun hn => h (he.trans hn)⟩
    · obtain ⟨i, hi, hchange⟩ := ih he
      exact ⟨i,hi.trans (Nat.lt_succ_self n),hchange⟩

/-- An antipodal path carries at least one colour change for every
deterministic antipodal assignment. -/
theorem antipodal_changes {X : Type*} (opp : X → X) (x : ℕ → X) (n : ℕ)
    (hx : x n = opp (x 0)) (colour : X → Bool) (hc : ∀ x, colour (opp x) ≠ colour x) :
    ∃ i < n, colour (x i) ≠ colour (x (i+1)) := by
  apply exists_change
  rw [hx]
  exact (hc _).symm

/-- Summing the individual edge-disagreement probabilities gives at
least one for a finite nonnegative mixture of antipodal colourings. -/
theorem disagreement_total_ge_one {H X : Type*} [Fintype H]
    (opp : X → X) (x : ℕ → X) (n : ℕ) (hx : x n = opp (x 0))
    (w : H → ℝ) (colour : H → X → Bool) (hw : ∀ h, 0 ≤ w h) (hn : ∑ h, w h = 1)
    (hc : ∀ h x, colour h (opp x) ≠ colour h x) :
    1 ≤ ∑ i ∈ Finset.range n, ∑ h, if colour h (x i) ≠ colour h (x (i+1)) then w h else 0 := by
  rw [Finset.sum_comm, ← hn]
  apply Finset.sum_le_sum
  intro h _
  obtain ⟨i,hi,hd⟩ := antipodal_changes opp x n hx (colour h) (hc h)
  calc
    w h = (if colour h (x i) ≠ colour h (x (i+1)) then w h else 0) := by simp [hd]
    _ ≤ _ := by
      apply Finset.single_le_sum
        (f := fun j => if colour h (x j) ≠ colour h (x (j+1)) then w h else 0)
      · intro j _
        by_cases hj : colour h (x j) ≠ colour h (x (j+1)) <;> simp [hj,hw h]
      · exact Finset.mem_range.2 hi

end QatlibQuantumEntanglement.Papers.BlochColor13
