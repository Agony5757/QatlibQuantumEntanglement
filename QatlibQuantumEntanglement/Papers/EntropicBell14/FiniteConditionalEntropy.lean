module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete conditional entropy of the binned distribution

The finite Shannon entropy identity used in arXiv:1409.0437v1, Eq. (6).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.EntropicBell14

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The right marginal of a finite joint probability table. -/
def marginal (p : A → B → ℝ) (b : B) : ℝ := ∑ a, p a b

/-- Finite conditional entropy with zero mass terms interpreted by
their product with the logarithm. -/
noncomputable def conditionalEntropy (p : A → B → ℝ) : ℝ :=
  -(∑ b, ∑ a, p a b * Real.log (p a b / marginal p b))

/-- Finite joint entropy of the same table. -/
noncomputable def jointEntropy (p : A → B → ℝ) : ℝ :=
  -(∑ b, ∑ a, p a b * Real.log (p a b))

/-- Shannon entropy of a finite one-outcome probability table. -/
noncomputable def entropy (p : B → ℝ) : ℝ := -(∑ b, p b * Real.log (p b))

omit [Fintype B] in
private theorem le_marginal (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (a : A) (b : B) :
    p a b ≤ marginal p b :=
  Finset.single_le_sum (fun c _ => hp c b) (Finset.mem_univ a)

/-- The binned conditional entropy is nonnegative, including empty
fibers with zero marginal weight. -/
theorem conditionalEntropy_nonneg (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) :
    0 ≤ conditionalEntropy p := by
  unfold conditionalEntropy
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro b _
  apply Finset.sum_nonpos
  intro a _
  by_cases hz : p a b = 0
  · simp [hz]
  · have ht : 0 < p a b := lt_of_le_of_ne (hp a b) (Ne.symm hz)
    have h := le_marginal p hp a b
    have hm := ht.trans_le h
    exact mul_nonpos_of_nonneg_of_nonpos (hp a b) (Real.log_nonpos (by positivity)
      ((div_le_one₀ hm).2 h))

/-- The exact finite chain identity matches Eq. (6) and holds with
zero entries and zero marginals. -/
theorem conditionalEntropy_eq_joint_sub (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) :
    conditionalEntropy p = jointEntropy p - entropy (marginal p) := by
  have h (a : A) (b : B) :
      p a b * Real.log (p a b / marginal p b) =
        p a b * Real.log (p a b) - p a b * Real.log (marginal p b) := by
    by_cases hz : p a b = 0
    · simp [hz]
    · have hm : 0 < marginal p b :=
        (lt_of_le_of_ne (hp a b) (Ne.symm hz)).trans_le (le_marginal p hp a b)
      rw [Real.log_div hz hm.ne', mul_sub]
  simp only [conditionalEntropy, jointEntropy, entropy, h, Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_mul]
  unfold marginal
  ring

end QatlibQuantumEntanglement.Papers.EntropicBell14
