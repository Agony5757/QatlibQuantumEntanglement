module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Schmidt-coefficient term in the pure-state Bell estimate

Loubenets and Namkung, arXiv:2110.08859v1, Theorem 3, Eqs. (27)–(28).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PureBipBell21

/-- The coefficient term in Eq. (27) for Schmidt probabilities. -/
noncomputable def schmidtTerm {I : Type*} [Fintype I] (weights : I → ℝ) : ℝ :=
  (∑ i, Real.sqrt (weights i))^2

/-- Normalized nonnegative Schmidt weights give the elementary
rank bound of Eq. (28). -/
theorem schmidtTerm_le_rank {I : Type*} [Fintype I] (weights : I → ℝ)
    (hweight : ∀ i, 0≤weights i) (hn : ∑ i, weights i=1) :
    schmidtTerm weights ≤ Fintype.card I := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (weights i))
    (fun _ => (1:ℝ))
  simp only [mul_one,Real.sq_sqrt (hweight _),hn,one_pow,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,one_mul] at h
  exact h

/-- The source's upper expression can replace its coefficient term
by the Schmidt carrier dimension while preserving either setting cap. -/
theorem coefficient_cap_le_rank_cap {I : Type*} [Fintype I] (weights : I → ℝ)
    (hweight : ∀ i, 0≤weights i) (hn : ∑ i, weights i=1) (s t : ℝ) :
    2*min (schmidtTerm weights) (min s t)-1 ≤ 2*min (Fintype.card I : ℝ) (min s t)-1 := by
  have h := min_le_min (schmidtTerm_le_rank weights hweight hn) (le_refl (min s t))
  linarith

end QatlibQuantumEntanglement.Papers.PureBipBell21
