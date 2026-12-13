module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite Hardy witness for a pair and an independent observer

Adhikary, arXiv:2403.00010v3, §II, Theorem 1 and Eq. (3).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GenuineSelf24

/-- The joint and marginal entries of a pair box used by the witness. The
same local marginal applies across the paired observer's input choices. -/
structure PairBox where
  success : ℝ
  failure : ℝ
  forbidden : ℝ
  firstZeroPlus : ℝ
  secondZeroPlus : ℝ
  firstOneMinus : ℝ
  secondOnePlus : ℝ

/-- The finite marginal inequalities for a pair box with common marginals
across the opposite input choices. -/
def PairBox.Valid (b : PairBox) : Prop :=
  0 ≤ b.success ∧ b.success ≤ b.firstZeroPlus ∧ b.success ≤ b.secondZeroPlus ∧
  0 ≤ b.failure ∧ 0 ≤ b.forbidden ∧ 0 ≤ b.secondOnePlus ∧
  b.secondZeroPlus ≤ b.firstOneMinus + b.forbidden ∧
  b.firstOneMinus ≤ b.failure + b.secondOnePlus

/-- The success event of a pair-independent-observer box. -/
noncomputable def successWeight (b : PairBox) (c₀ : ℝ) : ℝ := b.success * c₀

/-- The comparison event with all three setting-one outcomes negative. -/
noncomputable def failureWeight (b : PairBox) (c₁ : ℝ) : ℝ := b.failure * (1 - c₁)

/-- The total weight of Eq. (3)'s three forbidden events for this partition. -/
noncomputable def forbiddenWeight (b : PairBox) (c₀ c₁ : ℝ) : ℝ :=
  b.forbidden + b.secondOnePlus * c₀ + b.firstZeroPlus * c₁

/-- The success surplus is bounded by the total forbidden mass. The cyclic
order of the events gives this form for any of the three pair partitions. -/
theorem pair_witness_le (b : PairBox) (hbvalid : b.Valid) (c₀ c₁ : ℝ)
    (hc₀ : 0 ≤ c₀) (hc₀' : c₀ ≤ 1) (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1) :
    successWeight b c₀ ≤ failureWeight b c₁ + forbiddenWeight b c₀ c₁ := by
  obtain ⟨success_nonneg, success_le_first, success_le_second, failure_nonneg, forbidden_nonneg,
    one_second_nonneg, marginal_le_forbidden_add, first_minus_le_failure_add⟩ := hbvalid
  have hfirst : b.success * c₀ * c₁ ≤ b.firstZeroPlus * c₁ := by
    apply mul_le_mul_of_nonneg_right _ hc₁
    calc
      b.success * c₀ ≤ b.success * 1 := mul_le_mul_of_nonneg_left hc₀' success_nonneg
      _ ≤ b.firstZeroPlus := by simpa using success_le_first
  have hbound : b.success ≤ b.failure + b.secondOnePlus + b.forbidden := by
    linarith [success_le_second, marginal_le_forbidden_add, first_minus_le_failure_add]
  have hrest := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbound hc₀) (sub_nonneg.mpr hc₁')
  have hb : b.failure * c₀ * (1 - c₁) ≤ b.failure * (1 - c₁) := by
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hc₁')
    simpa using mul_le_mul_of_nonneg_left hc₀' failure_nonneg
  have hq : b.secondOnePlus * c₀ * (1 - c₁) ≤ b.secondOnePlus * c₀ := by
    simpa using mul_le_mul_of_nonneg_left (show 1 - c₁ ≤ 1 by linarith)
      (mul_nonneg one_second_nonneg hc₀)
  have hf : b.forbidden * c₀ * (1 - c₁) ≤ b.forbidden := by
    calc
      b.forbidden * c₀ * (1 - c₁) ≤ b.forbidden * c₀ * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg forbidden_nonneg hc₀)
      _ ≤ b.forbidden := by
        simpa using mul_le_mul_of_nonneg_left hc₀' forbidden_nonneg
  unfold successWeight failureWeight forbiddenWeight
  linarith [show b.success * c₀ = b.success * c₀ * c₁ + b.success * c₀ * (1 - c₁) by ring,
    show (b.failure + b.secondOnePlus + b.forbidden) * c₀ * (1 - c₁) =
      b.failure * c₀ * (1 - c₁) + b.secondOnePlus * c₀ * (1 - c₁) +
        b.forbidden * c₀ * (1 - c₁) by ring]

/-- For a finite mixture of cyclically ordered pair partitions, the three
exact zero constraints imply the nonpositive Hardy surplus. -/
theorem mixtures_no_positive_surplus {Λ : Type*} [Fintype Λ]
    (box : Λ → PairBox) (hbox : ∀ l, (box l).Valid) (c₀ c₁ w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l)
    (h₀ : ∀ l, 0 ≤ c₀ l) (h₀' : ∀ l, c₀ l ≤ 1)
    (h₁ : ∀ l, 0 ≤ c₁ l) (h₁' : ∀ l, c₁ l ≤ 1)
    (hzero : ∑ l, w l * forbiddenWeight (box l) (c₀ l) (c₁ l) = 0) :
    (∑ l, w l * successWeight (box l) (c₀ l)) ≤
      ∑ l, w l * failureWeight (box l) (c₁ l) := by
  calc
    _ ≤ ∑ l, w l * (failureWeight (box l) (c₁ l) + forbiddenWeight (box l) (c₀ l) (c₁ l)) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (pair_witness_le (box l) (hbox l) _ _ (h₀ l) (h₀' l) (h₁ l) (h₁' l)) (hw l)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, hzero, add_zero]

end QatlibQuantumEntanglement.Papers.GenuineSelf24
