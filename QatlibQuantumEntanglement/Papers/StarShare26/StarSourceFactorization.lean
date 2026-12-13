module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Factorization over finite independent star-network sources

ArXiv:2601.20403v1, Eqs. (2) and (9).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.StarShare26

variable {N : Type*} [Fintype N] [DecidableEq N] {Ω : N → Type*} [∀ i, Fintype (Ω i)]

/-- The independent-source joint weight multiplied by the product response. -/
noncomputable def starMoment (p correlation : ∀ i, Ω i → ℝ) : ℝ :=
  ∑ hidden : ∀ i, Ω i, (∏ i, p i (hidden i)) * ∏ i, correlation i (hidden i)

/-- The finite independent star correlator is exactly the product of branch
correlators, for arbitrary finite source alphabets on each branch. -/
theorem starMoment_factorizes (p correlation : ∀ i, Ω i → ℝ) :
    starMoment p correlation = ∏ i, ∑ l, p i l * correlation i l := by
  simp_rw [starMoment, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i l => p i l * correlation i l)).symm

/-- Independent normalized branches give total mass one for the full network. -/
theorem independent_normalized (p : ∀ i, Ω i → ℝ) (hn : ∀ i, ∑ l, p i l = 1) :
    (∑ hidden : ∀ i, Ω i, ∏ i, p i (hidden i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hn]

/-- The absolute correlator of the independent model remains in the unit
interval when each branch response is bounded and each source is normalized. -/
theorem starMoment_abs_le (p correlation : ∀ i, Ω i → ℝ)
    (hp : ∀ i l, 0 ≤ p i l) (hn : ∀ i, ∑ l, p i l = 1)
    (hc : ∀ i l, |correlation i l| ≤ 1) : |starMoment p correlation| ≤ 1 := by
  rw [starMoment_factorizes, Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  calc
    _ ≤ ∑ l, |p i l * correlation i l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, p i l := Finset.sum_le_sum fun l _ => by
      rw [abs_mul, abs_of_nonneg (hp i l)]
      simpa using mul_le_mul_of_nonneg_left (hc i l) (hp i l)
    _ = _ := hn i

end QatlibQuantumEntanglement.Papers.StarShare26
