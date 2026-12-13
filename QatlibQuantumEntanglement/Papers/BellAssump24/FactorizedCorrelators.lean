module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite factorization and the CHSH bound

The factorized correlation model underlying arXiv:2403.03780v1,
Eqs. (1) and (5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.BellAssump24

/-- The signed CHSH combination of four setting-pair correlations. -/
def value (E : Bool → Bool → ℝ) : ℝ :=
  E false false + E false true + E true false - E true true

/-- The correlation table built from two response means and
a common weighting of finite labels. -/
def correlation {H : Type*} [Fintype H] (w : H → ℝ) (a b : H → Bool → ℝ)
    (x y : Bool) : ℝ :=
  ∑ h, w h * (a h x * b h y)

/-- Under the unit interval bounds on the two responses at each
side, a factorized setting table has absolute CHSH value at most two. -/
theorem factor_abs_le (a b : Bool → ℝ) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1) :
    |value (fun x y => a x * b y)| ≤ 2 := by
  have hp : |b false + b true| + |b false - b true| ≤ 2 := by
    have h₀ := abs_le.mp (hb false)
    have h₁ := abs_le.mp (hb true)
    rcases le_total 0 (b false + b true) with hsum | hsum <;>
      rcases le_total 0 (b false - b true) with hdiff | hdiff <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hsum, hdiff] <;>
      linarith
  rw [show value (fun x y => a x * b y) =
    a false * (b false + b true) + a true * (b false - b true) by unfold value; ring]
  calc
    _ ≤ |a false * (b false + b true)| + |a true * (b false - b true)| := abs_add_le _ _
    _ ≤ |b false + b true| + |b false - b true| := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha false) (abs_nonneg _))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha true) (abs_nonneg _))
    _ ≤ _ := hp

/-- The finite common-label correlation formula implies CHSH under
nonnegative normalized weights independent of the setting pair. -/
theorem factorized_abs_le {H : Type*} [Fintype H] (w : H → ℝ) (a b : H → Bool → ℝ)
    (hw : ∀ h, 0 ≤ w h) (ht : ∑ h, w h = 1)
    (ha : ∀ h x, |a h x| ≤ 1) (hb : ∀ h y, |b h y| ≤ 1) :
    |value (correlation w a b)| ≤ 2 := by
  have he : value (correlation w a b) =
      ∑ h, w h * value (fun x y => a h x * b h y) := by
    unfold value correlation
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [he]
  calc
    _ ≤ ∑ h, |w h * value (fun x y => a h x * b h y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, w h * 2 := by
      apply Finset.sum_le_sum
      intro h _
      rw [abs_mul, abs_of_nonneg (hw h)]
      exact mul_le_mul_of_nonneg_left (factor_abs_le (a h) (b h) (ha h) (hb h)) (hw h)
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

/-- A setting-pair table of score four has no factorization with a
common normalized hidden distribution and bounded local responses. -/
theorem no_common_factorization_of_score_four {H : Type*} [Fintype H]
    (E : Bool → Bool → ℝ) (hE : value E = 4) (w : H → ℝ) (a b : H → Bool → ℝ)
    (hw : ∀ h, 0 ≤ w h) (ht : ∑ h, w h = 1)
    (ha : ∀ h x, |a h x| ≤ 1) (hb : ∀ h y, |b h y| ≤ 1) : E ≠ correlation w a b := by
  intro he
  have h := factorized_abs_le w a b hw ht ha hb
  rw [← he, hE] at h
  norm_num at h

end QatlibQuantumEntanglement.Papers.BellAssump24
