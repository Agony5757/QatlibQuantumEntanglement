module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The convex fidelity certificate and its weighted averaging step

ArXiv:1812.09117v4, Eq. (4) and Appendix B.4, Eqs. (33), (40).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FiniteSelf18

/-- Equation (4) as the maximum of a constant and an affine certificate. -/
noncomputable def fidelityBound (S : ℝ) : ℝ :=
  max 40 (12 + (4 + 5 * Real.sqrt 2) * (5 * S - 8)) / 80

/-- Relabeling a Bernoulli winning parameter to the paper's CHSH scale
commutes with normalized finite averaging. -/
theorem average_chsh {T : Type*} [Fintype T] (w q : T → ℝ) (hn : ∑ i, w i = 1) :
    (∑ i, w i * (8 * q i - 4)) = 8 * (∑ i, w i * q i) - 4 := by
  calc
    _ = ∑ i, (8 * (w i * q i) - w i * 4) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hn, one_mul]

/-- The reported convex fidelity lower bound is preserved under normalized
averaging of any finite collection of CHSH estimates. -/
theorem fidelityBound_average {T : Type*} [Fintype T] (w S : T → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    fidelityBound (∑ i, w i * S i) ≤ ∑ i, w i * fidelityBound (S i) := by
  let slope := 4 + 5 * Real.sqrt 2
  let lin (s : ℝ) := 12 + slope * (5 * s - 8)
  have hlin : ∑ i, w i * lin (S i) = lin (∑ i, w i * S i) := by
    calc
      _ = ∑ i, ((5 * slope) * (w i * S i) + (12 - 8 * slope) * w i) :=
        Finset.sum_congr rfl fun _ _ => by dsimp [lin]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn]; dsimp [lin]; ring
  have hconst : (40 : ℝ) ≤ ∑ i, w i * max 40 (lin (S i)) := by
    calc
      _ = ∑ i, w i * 40 := by rw [← Finset.sum_mul, hn, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
  have hpart : lin (∑ i, w i * S i) ≤ ∑ i, w i * max 40 (lin (S i)) := by
    rw [← hlin]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i)
  change max 40 (lin (∑ i, w i * S i)) / 80 ≤ ∑ i, w i * (max 40 (lin (S i)) / 80)
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (max_le hconst hpart) (by norm_num)

end QatlibQuantumEntanglement.Papers.FiniteSelf18
