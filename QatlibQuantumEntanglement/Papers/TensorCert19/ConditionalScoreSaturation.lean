module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The finite conditional-score saturation step in parallel testing

ArXiv:1909.12759v6, Theorem 1 and the conditional expression used in its proof.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TensorCert19

/-- If a finite weighted average reaches the common upper bound, every
positive-weight conditional score reaches the same upper bound. -/
theorem supported_score_saturates {I : Type*} [Fintype I] (p s : I → ℝ) (bound : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hs : ∀ i, s i ≤ bound)
    (hm : ∑ i, p i * s i = bound) (i : I) (hpi : 0 < p i) :
    s i = bound := by
  have hz : (∑ j, p j * (bound - s j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hn, hm, one_mul, sub_self]
  have hnon (j : I) : 0 ≤ p j * (bound - s j) := mul_nonneg (hp j) (sub_nonneg.mpr (hs j))
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnon j)).mp hz i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hpi.ne')).symm

/-- For an independent next outcome the conditional probability given a
nonzero prefix weight is exactly its marginal. -/
theorem independent_conditioning {O : Type*} [Fintype O] (p : O → ℝ)
    (hp : ∑ o, p o = 1) (prefixMass : ℝ) (hpre : prefixMass ≠ 0) (o : O) :
    prefixMass * p o / (∑ t, prefixMass * p t) = p o := by
  rw [← Finset.mul_sum, hp, mul_one, mul_div_cancel_left₀ _ hpre]

end QatlibQuantumEntanglement.Papers.TensorCert19
