module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite vertex mixtures for the Bell and contextuality trade-off

Porto et al., arXiv:2405.02964v2, §3 Result 1 and §4 Eqs. (13)–(16).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.LocalCtx24

variable {V : Type*} [Fintype V]

/-- Score of a weighted finite collection of vertices. -/
def average (w s : V → ℝ) : ℝ := ∑ v, w v * s v

/-- For vertices with both normalized scores at most one and with at
least one of them nonpositive, every normalized nonnegative mixture
obeys the trade-off. -/
theorem tradeoff_of_vertex_cases (w bell ctx : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hn : ∑ v, w v = 1)
    (hb : ∀ v, bell v ≤ 1) (hc : ∀ v, ctx v ≤ 1)
    (hcase : ∀ v, bell v ≤ 0 ∨ ctx v ≤ 0) :
    average w bell + average w ctx ≤ 1 := by
  unfold average
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ v, w v := by
      apply Finset.sum_le_sum
      intro v _
      have h : bell v + ctx v ≤ 1 := by
        rcases hcase v with h | h <;> linarith [hb v,hc v]
      rw [← mul_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw v)
    _ = _ := hn

/-- If a normalized Bell functional attains one, the contextuality
score of the same mixture is nonpositive. -/
theorem contextuality_le_of_bell_max (w bell ctx : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hn : ∑ v, w v = 1)
    (hb : ∀ v, bell v ≤ 1) (hc : ∀ v, ctx v ≤ 1)
    (hcase : ∀ v, bell v ≤ 0 ∨ ctx v ≤ 0) (h : average w bell = 1) :
    average w ctx ≤ 0 := by
  linarith [tradeoff_of_vertex_cases w bell ctx hw hn hb hc hcase]

/-- A normalized score is at most the nonclassical weight of any
decomposition into a nonpositive-score part and a bounded remainder. -/
theorem score_le_mixing_weight (s₀ s₁ t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : s₀ ≤ 0) (h₁ : s₁ ≤ 1) :
    (1-t)*s₀+t*s₁ ≤ t := by
  have hl := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') h₀
  have hr := mul_le_mul_of_nonneg_left h₁ ht
  linarith

end QatlibQuantumEntanglement.Papers.LocalCtx24
