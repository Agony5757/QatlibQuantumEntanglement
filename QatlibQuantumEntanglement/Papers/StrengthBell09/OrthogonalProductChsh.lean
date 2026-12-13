module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strengthened CHSH bound for orthogonal local pairs

The product-state and finite-separable correlation cases of
arXiv:0908.0267v2, Eq. (1) and the RUS bound.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.StrengthBell09

/-- Product correlation for two choices on either side. -/
def productScore (a a' b b' : ℝ) : ℝ := a * (b + b') + a' * (b - b')

/-- If the local components lie in their two-dimensional unit disks,
the product CHSH value has the strengthened bound √2. -/
theorem product_abs_le (a a' b b' : ℝ) (ha : a ^ 2 + a' ^ 2 ≤ 1) (hb : b ^ 2 + b' ^ 2 ≤ 1) :
    |productScore a a' b b'| ≤ Real.sqrt 2 := by
  have hcs : productScore a a' b b' ^ 2 ≤ (a ^ 2 + a' ^ 2) * (2 * (b ^ 2 + b' ^ 2)) := by
    unfold productScore
    nlinarith [sq_nonneg (a * (b - b') - a' * (b + b'))]
  have hprod : (a ^ 2 + a' ^ 2) * (2 * (b ^ 2 + b' ^ 2)) ≤ 2 := by
    calc
      _ ≤ 1 * (2 * (b ^ 2 + b' ^ 2)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ 2 := by linarith
  have hs := (sq_le_sq₀ (abs_nonneg (productScore a a' b b')) (Real.sqrt_nonneg 2)).mp
  apply hs
  rw [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact hcs.trans hprod

/-- The upper bound is sharp in the disk model under orthogonal local measurement axes. -/
theorem productScore_attained :
    productScore 1 0 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) = Real.sqrt 2 := by
  unfold productScore
  ring

/-- A finite separable mixture of product disk components preserves
the strengthened bound. -/
theorem finite_separable_abs_le {H : Type*} [Fintype H] (w a a' b b' : H → ℝ)
    (hw : ∀ k, 0 ≤ w k) (ht : ∑ k, w k = 1)
    (ha : ∀ k, a k ^ 2 + a' k ^ 2 ≤ 1) (hb : ∀ k, b k ^ 2 + b' k ^ 2 ≤ 1) :
    |∑ k, w k * productScore (a k) (a' k) (b k) (b' k)| ≤ Real.sqrt 2 := by
  calc
    _ ≤ ∑ k, |w k * productScore (a k) (a' k) (b k) (b' k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * Real.sqrt 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (product_abs_le _ _ _ _ (ha k) (hb k)) (hw k)
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

end QatlibQuantumEntanglement.Papers.StrengthBell09
