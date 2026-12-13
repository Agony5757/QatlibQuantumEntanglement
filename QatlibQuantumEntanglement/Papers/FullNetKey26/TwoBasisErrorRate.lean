module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimizing the two-basis mismatch expression for diagonal correlations

ArXiv:2603.20035v1, Eqs. (6)–(7), for real orthonormal directions.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.FullNetKey26

private theorem first_coordinate (a b c d e f : ℝ)
    (hu : a^2+b^2+c^2=1) (hv : d^2+e^2+f^2=1) (huv : a*d+b*e+c*f=0) :
    a^2 + d^2 ≤ 1 := by
  have h : (1-a^2-d^2)^2 + (a*b+d*e)^2 + (a*c+d*f)^2 = 1-(a^2+d^2) := by
    linear_combination a^2*hu + d^2*hv + 2*a*d*huv
  nlinarith only [h, sq_nonneg (1-a^2-d^2), sq_nonneg (a*b+d*e), sq_nonneg (a*c+d*f)]

/-- A coordinate has at most one unit of combined weight in two orthonormal directions. -/
theorem coordinate_budget (u v : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) (huv : ∑ i, u i * v i = 0)
    (i : Fin 3) : u i ^ 2 + v i ^ 2 ≤ 1 := by
  simp only [Fin.sum_univ_three] at hu hv huv
  fin_cases i
  · exact first_coordinate _ _ _ _ _ _ hu hv huv
  · exact first_coordinate (u 1) (u 0) (u 2) (v 1) (v 0) (v 2)
      (by linarith only [hu]) (by linarith only [hv]) (by linarith only [huv])
  · exact first_coordinate (u 2) (u 0) (u 1) (v 2) (v 0) (v 1)
      (by linarith only [hu]) (by linarith only [hv]) (by linarith only [huv])

/-- Same-basis signed correlation for a diagonal real tensor and unit direction. -/
noncomputable def diagonalCorrelation (t u : Fin 3 → ℝ) : ℝ := ∑ i, t i * u i ^ 2

/-- The paper's two-setting error expression with each outcome labeling
chosen for the sign of its basis correlation. -/
noncomputable def twoBasisError (t u v : Fin 3 → ℝ) : ℝ :=
  (2 - |diagonalCorrelation t u| - |diagonalCorrelation t v|) / 4

/-- Ordered absolute diagonal entries yield the lower bound in (7). -/
theorem error_lower_bound (t u v : Fin 3 → ℝ)
    (h₀ : |t 1| ≤ |t 0|) (h₁ : |t 2| ≤ |t 1|)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) (huv : ∑ i, u i * v i = 0) :
    (2 - |t 0| - |t 1|) / 4 ≤ twoBasisError t u v := by
  let w (i : Fin 3) := u i ^ 2 + v i ^ 2
  have hw (i) : w i ≤ 1 := coordinate_budget u v hu hv huv i
  have hsum : w 0 + w 1 + w 2 = 2 := by
    simp only [Fin.sum_univ_three] at hu hv
    dsimp [w]
    linarith only [hu, hv]
  have hscore (x : Fin 3 → ℝ) :
      |diagonalCorrelation t x| ≤ ∑ i, |t i| * x i ^ 2 := by
    unfold diagonalCorrelation
    refine (Finset.abs_sum_le_sum_abs (fun i : Fin 3 => t i * x i ^ 2) Finset.univ).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
  have hweighted : ∑ i, |t i| * w i ≤ |t 0| + |t 1| := by
    simp only [Fin.sum_univ_three]
    have hgap₀ := mul_le_mul_of_nonneg_right (hw 0) (sub_nonneg.mpr (h₁.trans h₀))
    have hgap₁ := mul_le_mul_of_nonneg_right (hw 1) (sub_nonneg.mpr h₁)
    have hmass := congrArg (fun a : ℝ => |t 2| * a) hsum
    nlinarith only [hgap₀, hgap₁, hmass]
  have hcombined := add_le_add (hscore u) (hscore v)
  rw [← Finset.sum_add_distrib] at hcombined
  simp only [← mul_add] at hcombined
  unfold twoBasisError
  linarith only [hcombined, hweighted]

/-- The two Cartesian directions attaining the bound give exact mismatch. -/
theorem cartesian_error (t : Fin 3 → ℝ) :
    twoBasisError t ![1,0,0] ![0,1,0] = (2 - |t 0| - |t 1|) / 4 := by
  norm_num [twoBasisError, diagonalCorrelation, Fin.sum_univ_three]

end QatlibQuantumEntanglement.Papers.FullNetKey26
