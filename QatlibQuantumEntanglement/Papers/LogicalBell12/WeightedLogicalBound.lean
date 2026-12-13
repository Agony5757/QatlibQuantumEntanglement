module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Logical Bell inequalities from inconsistent global assignments

Abramsky and Hardy, arXiv:1203.1352v6, §§II, IV–V.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LogicalBell12

variable {S I : Type*} [Fintype S] [Fintype I]

/-- The probability that a formula holds under a finite hidden distribution. -/
def probability (q : S → ℝ) (holds : S → Bool) : ℝ :=
  ∑ s, if holds s then q s else 0

/-- For nonnegative formula weights, if every global assignment violates a
formula of weight at least m, then the expected weight of satisfied formulas
is bounded by the total formula weight minus m. -/
theorem weighted_bound (q : S → ℝ) (w : I → ℝ) (holds : S → I → Bool) (m : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hn : ∑ s, q s = 1) (hw : ∀ i, 0 ≤ w i)
    (hfail : ∀ s, ∃ i, holds s i = false ∧ m ≤ w i) :
    ∑ i, w i * probability q (fun s => holds s i) ≤ (∑ i, w i) - m := by
  classical
  let earned := fun s i => if holds s i then w i else 0
  have hscore (s : S) : ∑ i, earned s i ≤ (∑ i, w i) - m := by
    obtain ⟨j, hj, hm⟩ := hfail s
    have h₀ : earned s j = 0 := by simp [earned, hj]
    have hle : ∑ i ∈ Finset.univ.erase j, earned s i ≤ ∑ i ∈ Finset.univ.erase j, w i := by
      apply Finset.sum_le_sum
      intro i _
      simp only [earned]
      split
      · exact le_rfl
      · exact hw i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), h₀, add_zero]
    have ht := Finset.sum_erase_add (Finset.univ : Finset I) w (Finset.mem_univ j)
    linarith
  calc
    ∑ i, w i * probability q (fun s => holds s i) = ∑ s, ∑ i, q s * earned s i := by
      simp only [probability, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : holds s i = true <;> simp [h, earned, mul_comm]
    _ = ∑ s, q s * (∑ i, earned s i) := by simp only [Finset.mul_sum]
    _ ≤ ∑ s, q s * ((∑ i, w i) - m) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hscore s) (hq s)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

/-- An inconsistent list of N propositions has a sum of success
probabilities at most N−1, as in Eq. (1). -/
theorem inconsistent_bound (q : S → ℝ) (holds : S → I → Bool)
    (hq : ∀ s, 0 ≤ q s) (hn : ∑ s, q s = 1)
    (hfail : ∀ s, ∃ i, holds s i = false) :
    ∑ i, probability q (fun s => holds s i) ≤ (Fintype.card I : ℝ) - 1 := by
  have h (s : S) : ∃ i, holds s i = false ∧ (1 : ℝ) ≤ 1 := by
    obtain ⟨i, hi⟩ := hfail s
    exact ⟨i, hi, le_rfl⟩
  simpa using weighted_bound q (fun _ => 1) holds 1 hq hn (fun _ => zero_le_one) h

end QatlibQuantumEntanglement.Papers.LogicalBell12
