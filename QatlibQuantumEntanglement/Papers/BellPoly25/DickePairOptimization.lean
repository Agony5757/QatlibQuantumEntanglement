module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite Dicke-pair score maximum

The coefficient optimization of arXiv:2512.09034v2,
Eqs. (4), (6) and (7) after reduction to disjoint Dicke pairs.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BellPoly25

variable {I : Type*} [Fintype I]

/-- Bell score after reducing to disjoint pairs of Dicke amplitudes. -/
def pairedScore (A u v : I → ℝ) : ℝ := ∑ i, A i * (u i * v i)

/-- For nonnegative Dicke weights, every normalized pair assignment
has score at most half the largest pair coefficient. -/
theorem pairedScore_le (A u v : I → ℝ) (hA : ∀ i, 0 ≤ A i) (i₀ : I)
    (hmax : ∀ i, A i ≤ A i₀) (hn : ∑ i, (u i ^ 2 + v i ^ 2) = 1) :
    pairedScore A u v ≤ A i₀ / 2 := by
  calc
    pairedScore A u v ≤ ∑ i, A i * ((u i ^ 2 + v i ^ 2) / 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u i - v i)]) (hA i)
    _ ≤ ∑ i, A i₀ * ((u i ^ 2 + v i ^ 2) / 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hmax i) (by positivity)
    _ = A i₀ / 2 := by
      rw [← Finset.mul_sum]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hn, one_mul]

/-- The normalized amplitudes of the equal superposition containing
only one of the disjoint pairs. -/
noncomputable def equalPair [DecidableEq I] (i₀ : I) (i : I) : ℝ :=
  if i = i₀ then Real.sqrt 2 / 2 else 0

/-- Concentrating on one balanced pair attains exactly half its
coefficient while retaining unit total squared amplitude. -/
theorem equalPair_attains [DecidableEq I] (A : I → ℝ) (i₀ : I) :
    (∑ i, (equalPair i₀ i ^ 2 + equalPair i₀ i ^ 2)) = 1 ∧
      pairedScore A (equalPair i₀) (equalPair i₀) = A i₀ / 2 := by
  have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rw [Finset.sum_add_distrib]
    simp only [equalPair, ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs]
    norm_num
  · unfold pairedScore
    have h (i : I) : equalPair i₀ i * equalPair i₀ i = if i = i₀ then 1 / 2 else 0 := by
      by_cases hi : i = i₀ <;> simp [equalPair, hi, ← sq, hs]
    simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

end QatlibQuantumEntanglement.Papers.BellPoly25
