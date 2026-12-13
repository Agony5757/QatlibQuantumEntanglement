module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Order

/-!
# Finite local-hidden-state assemblage reconstruction

ArXiv:1603.08532v3, Eq. (2) and the common reduced-state condition.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SteerFrame16

open Matrix
open scoped ComplexOrder

variable {X A L I : Type*} [Fintype A] [Fintype L] [Fintype I]

/-- The finite hidden-state model with nonnegative conditional response weights. -/
noncomputable def assemblage (D : X → A → L → ℝ) (H : L → Matrix I I ℂ)
    (x : X) (a : A) : Matrix I I ℂ := ∑ l, D x a l • H l

omit [Fintype A] [Fintype I] in
/-- Every subnormalized conditional operator is positive. -/
theorem assemblage_pos (D : X → A → L → ℝ) (H : L → Matrix I I ℂ)
    (hD : ∀ x a l, 0 ≤ D x a l) (hH : ∀ l, (H l).PosSemidef)
    (x : X) (a : A) : (assemblage D H x a).PosSemidef := by
  unfold assemblage
  exact Matrix.posSemidef_sum _ fun l _ => (hH l).smul (hD x a l)

omit [Fintype I] in
/-- Summing all outcomes at any setting recovers the same
finite hidden-state marginal. -/
theorem common_marginal (D : X → A → L → ℝ) (H : L → Matrix I I ℂ)
    (hD : ∀ x l, ∑ a, D x a l = 1) (x : X) :
    (∑ a, assemblage D H x a) = ∑ l, H l := by
  unfold assemblage
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hD, one_smul]

/-- A normalized hidden-state marginal gives a normalized assemblage
at every setting. -/
theorem marginal_trace (D : X → A → L → ℝ) (H : L → Matrix I I ℂ)
    (hD : ∀ x l, ∑ a, D x a l = 1) (hH : (∑ l, H l).trace = 1) (x : X) :
    (∑ a, assemblage D H x a).trace = 1 := by
  rw [common_marginal D H hD, hH]

end QatlibQuantumEntanglement.Papers.SteerFrame16
