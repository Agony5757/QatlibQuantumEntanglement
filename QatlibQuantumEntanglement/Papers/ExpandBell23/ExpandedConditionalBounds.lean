module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite conditioning for the expanded Bell functional

ArXiv:2308.07030v3, Definition 2, Eq. (7), and Lemma 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpandBell23

variable {C O : Type*} [Fintype C] [Fintype O]

/-- An expanded score sums conditional seed scores, weighted by the
spectator outcome mass and the seed coefficient. -/
def expanded (w : C → ℝ) (p s : C → O → ℝ) : ℝ :=
  ∑ c, w c * ∑ o, p c o * s c o

/-- Normalized nonnegative outcome weights preserve every per-seed
upper value. Nonnegative seed coefficients preserve their sum. -/
theorem expanded_le (w : C → ℝ) (p s : C → O → ℝ) (bound : C → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hp : ∀ c o, 0 ≤ p c o) (hn : ∀ c, ∑ o, p c o = 1)
    (hb : ∀ c o, s c o ≤ bound c) :
    expanded w p s ≤ ∑ c, w c * bound c := by
  unfold expanded
  apply Finset.sum_le_sum
  intro c _
  apply mul_le_mul_of_nonneg_left _ (hw c)
  calc
    _ ≤ ∑ o, p c o * bound c :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hb c o) (hp c o)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

/-- The gap to the sum of the seed optima is exactly the weighted sum
of individual conditional gaps. -/
theorem expanded_gap (w : C → ℝ) (p s : C → O → ℝ) (bound : C → ℝ)
    (hn : ∀ c, ∑ o, p c o = 1) :
    (∑ c, w c * bound c) - expanded w p s =
      ∑ c, ∑ o, w c * p c o * (bound c - s c o) := by
  unfold expanded
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hn,
    one_mul]

/-- Exact saturation holds if every outcome of positive weighted mass
attains the corresponding seed value. -/
theorem expanded_eq_of_saturated_support (w : C → ℝ) (p s : C → O → ℝ) (bound : C → ℝ)
    (hn : ∀ c, ∑ o, p c o = 1)
    (hs : ∀ c o, w c * p c o ≠ 0 → s c o = bound c) :
    expanded w p s = ∑ c, w c * bound c := by
  have h₀ (c : C) (o : O) : w c * p c o * (bound c - s c o) = 0 := by
    by_cases h : w c * p c o = 0
    · simp [h]
    · simp [hs c o h]
  have h := expanded_gap w p s bound hn
  simp only [h₀,Finset.sum_const_zero] at h
  exact (sub_eq_zero.mp h).symm

end QatlibQuantumEntanglement.Papers.ExpandBell23
