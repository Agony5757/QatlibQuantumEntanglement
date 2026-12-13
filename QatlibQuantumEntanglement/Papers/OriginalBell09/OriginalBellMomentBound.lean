module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The original three-setting Bell inequality under a finite moment condition

Loubenets, arXiv:0903.4454v3, Eqs. (6)–(7).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.OriginalBell09

/-- For bounded scalar responses, the difference is controlled by
the complement of their product. -/
theorem difference_abs_le (a b c : ℝ) (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1) :
    |a*(b-c)| ≤ 1-b*c := by
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have h₁ := mul_nonneg (sub_nonneg.mpr hb'.2) (by linarith [hc'.1] : 0≤1+c)
  have h₂ := mul_nonneg (by linarith [hb'.1] : 0≤1+b) (sub_nonneg.mpr hc'.2)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
  rw [one_mul,abs_le]
  constructor <;> linarith

variable {H : Type*} [Fintype H]

/-- The common-label correlation induced by bounded local responses. -/
def meanPair (w a b : H → ℝ) : ℝ := ∑ i, w i*a i*b i

/-- The finite form of the original Bell inequality with the source's
moment condition, allowing either sign convention. -/
theorem original_bound (w a a' b c : H → ℝ) (σ : ℝ)
    (hw : ∀ i, 0≤w i) (hn : ∑ i, w i=1)
    (ha : ∀ i, |a i|≤1) (hb : ∀ i, |b i|≤1) (hc : ∀ i, |c i|≤1)
    (hcond : 0 ≤ ∑ i, w i*c i*(b i-σ*a' i)) :
    |meanPair w a b-meanPair w a c| ≤ 1-σ*meanPair w a' c := by
  have hmc : σ*meanPair w a' c ≤ meanPair w b c := by
    have hrewrite : (∑ i, w i*c i*(b i-σ*a' i)) =
        meanPair w b c-σ*meanPair w a' c := by
      unfold meanPair
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrewrite] at hcond
    linarith
  have he : meanPair w a b - meanPair w a c = ∑ i, w i*(a i*(b i-c i)) := by
    unfold meanPair
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i*(1-b i*c i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (difference_abs_le _ _ _ (ha i) (hb i) (hc i)) (hw i)
    _ = 1-meanPair w b c := by
      unfold meanPair
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hn,mul_assoc]
    _ ≤ _ := by linarith

end QatlibQuantumEntanglement.Papers.OriginalBell09
