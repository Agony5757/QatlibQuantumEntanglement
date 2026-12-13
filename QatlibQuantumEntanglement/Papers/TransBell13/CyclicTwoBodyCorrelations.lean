module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Finite cyclic two-body correlators

The fixed-displacement correlations of arXiv:1312.0265v2, §3.2.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TransBell13

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The two-body correlation at fixed displacement around a finite ring. -/
def correlationAt (a b : G → ℝ) (distance : G) : ℝ :=
  ∑ i, a i * b (i + distance)

/-- Simultaneously translating both response tables preserves the
finite one-body sum. -/
theorem translated_sum (a : G → ℝ) (s : G) : (∑ i, a (i + s)) = ∑ i, a i :=
  Equiv.sum_comp (Equiv.addRight s) a

/-- Fixed-distance correlation is invariant under simultaneous translation. -/
theorem translated_correlation (a b : G → ℝ) (distance s : G) :
    correlationAt (fun i => a (i + s)) (fun i => b (i + s)) distance =
      correlationAt a b distance := by
  unfold correlationAt
  simpa only [add_right_comm _ s distance] using
    (translated_sum (fun i => a i * b (i + distance)) s)

/-- Exchanging the two settings reverses the displacement. -/
theorem reversed_correlation (a b : G → ℝ) (distance : G) :
    correlationAt a b distance = correlationAt b a (-distance) := by
  unfold correlationAt
  symm
  calc
    (∑ i, b i * a (i + -distance)) =
        ∑ i, b (i + distance) * a ((i + distance) + -distance) :=
      (translated_sum (fun i => b i * a (i + -distance)) distance).symm
    _ = _ := by simp [mul_comm]

/-- Summing over all displacements recovers the product of the
one-body sums, including the diagonal at distance zero. -/
theorem summed_displacement (a b : G → ℝ) :
    (∑ s, correlationAt a b s) = (∑ i, a i) * ∑ j, b j := by
  unfold correlationAt
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft i) b

end QatlibQuantumEntanglement.Papers.TransBell13
