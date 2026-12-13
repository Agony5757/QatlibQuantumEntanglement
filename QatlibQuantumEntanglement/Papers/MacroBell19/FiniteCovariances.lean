module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Exact macroscopic covariance for independent pairs

Watts et al., arXiv:1911.09122v2, Eqs. (5)–(7).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MacroBell19

open scoped BigOperators

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

/-- Finite expectation on weighted outcomes. -/
def mean (w X : Ω → ℝ) : ℝ := ∑ ω, w ω * X ω

/-- The covariance used in the macroscopic Bell parameter. -/
def covariance (w X Y : Ω → ℝ) : ℝ :=
  mean w (fun ω => X ω * Y ω) - mean w X * mean w Y

private theorem mean_sum (w : Ω → ℝ) (F : I → Ω → ℝ) :
    mean w (fun ω => ∑ i, F i ω) = ∑ i, mean w (F i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- Sum observables have the sum of all microscopic cross-covariances. -/
theorem covariance_sums (w : Ω → ℝ) (X : I → Ω → ℝ) (Y : J → Ω → ℝ) :
    covariance w (fun ω => ∑ i, X i ω) (fun ω => ∑ j, Y j ω) =
      ∑ i, ∑ j, covariance w (X i) (Y j) := by
  unfold covariance
  simp only [Finset.sum_mul, Finset.mul_sum, mean_sum, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

/-- The cross covariances between distinct pairs vanish when their raw
product expectations factor. The exact same-pair terms survive. -/
theorem covariance_independent_pairs (w : Ω → ℝ) (X Y : I → Ω → ℝ)
    (hind : ∀ i j, i ≠ j →
      mean w (fun ω => X i ω * Y j ω) = mean w (X i) * mean w (Y j)) :
    covariance w (fun ω => ∑ i, X i ω) (fun ω => ∑ i, Y i ω) =
      ∑ i, covariance w (X i) (Y i) := by
  classical
  rw [covariance_sums]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_eq_single i
  · intro j _ hji
    exact sub_eq_zero.mpr (hind i j hji.symm)
  · simp

/-- Identical covariance for each independent pair gives the exact linear
scaling with the number of pairs. -/
theorem covariance_identical_pairs (w : Ω → ℝ) (X Y : I → Ω → ℝ) (c : ℝ)
    (hind : ∀ i j, i ≠ j →
      mean w (fun ω => X i ω * Y j ω) = mean w (X i) * mean w (Y j))
    (hc : ∀ i, covariance w (X i) (Y i) = c) :
    covariance w (fun ω => ∑ i, X i ω) (fun ω => ∑ i, Y i ω) = Fintype.card I * c := by
  rw [covariance_independent_pairs w X Y hind]
  simp [hc]

end QatlibQuantumEntanglement.Papers.MacroBell19
