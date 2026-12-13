module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic

/-!
# Finite classical distance and Bell-score postprocessing

Sengupta et al., arXiv:2012.06918v1, the classical-output restriction of
the discussion of resource distances and transformations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BellEntang20

variable {I O : Type*} [Fintype I] [Fintype O]

/-- The unhalved variation distance between finite behaviors. -/
noncomputable def distance (p q : I → ℝ) : ℝ := ∑ i, |p i-q i|

/-- Applying a finite classical output channel. -/
def process (K : I → O → ℝ) (p : I → ℝ) (o : O) : ℝ :=
  ∑ i, K i o * p i

/-- Variation distance cannot increase under a nonnegative
row-normalized joint postprocessing of the outcome. -/
theorem process_distance_le (K : I → O → ℝ) (p q : I → ℝ)
    (hk : ∀ i o, 0 ≤ K i o) (hn : ∀ i, ∑ o, K i o = 1) :
    distance (process K p) (process K q) ≤ distance p q := by
  unfold distance process
  calc
    _ ≤ ∑ o, ∑ i, K i o * |p i-q i| := by
      apply Finset.sum_le_sum
      intro o _
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (hk i o)])
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hn, one_mul]

omit [Fintype O] in
/-- The change of a Bell functional with coefficients in the signed
unit range is bounded by the original variation distance. -/
theorem score_difference_le (p q c : I → ℝ) (hc : ∀ i, |c i|≤1) :
    |(∑ i, c i*p i) - (∑ i, c i*q i)| ≤ distance p q := by
  unfold distance
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc i) (abs_nonneg (p i-q i))

end QatlibQuantumEntanglement.Papers.BellEntang20
