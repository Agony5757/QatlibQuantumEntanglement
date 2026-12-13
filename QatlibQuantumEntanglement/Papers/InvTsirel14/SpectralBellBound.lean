module

public import QatlibQuantumEntanglement.Papers.MultiSep14.ProductTensorBound
public import Mathlib.Analysis.Real.Sqrt

/-!
# The rectangular correlation-matrix Bell bound

The real vector formulation of arXiv:1402.0378v1, Eqs. (5), (7) and Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.InvTsirel14

open Matrix
open QatlibQuantumEntanglement.Papers.MultiSep14
open scoped Matrix.Norms.L2Operator

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- A Bell functional evaluated on the real vector correlations
in the source's Eq. (7). -/
def value (g : Matrix I J ℝ) (u : I → K → ℝ) (v : J → K → ℝ) : ℝ :=
  ∑ i, ∑ j, g i j * ∑ k, u i k * v j k

/-- Splitting the correlation vectors by coordinate expresses the
functional as a sum of genuine matrix bilinear forms. -/
theorem value_eq_sum_pairings (g : Matrix I J ℝ) (u : I → K → ℝ) (v : J → K → ℝ) :
    value g u v = ∑ k, (fun i => u i k) ⬝ᵥ (g *ᵥ fun j => v j k) := by
  simp only [value, dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, g i j * (u i k * v j k)) =
        ∑ i, ∑ k, ∑ j, g i j * (u i k * v j k) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, g i j * (u i k * v j k) := Finset.sum_comm
    _ = _ := by
      simp_rw [mul_left_comm]

private theorem column_length_sq {S : Type*} [Fintype S] (f : S → ℝ) :
    length f ^ 2 = ∑ i, f i ^ 2 := by
  simp [length, EuclideanSpace.real_norm_sq_eq]

private theorem column_length_sq_le {S : Type*} [Fintype S] (u : S → K → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) :
    (∑ k, length (fun i => u i k) ^ 2) ≤ Fintype.card S := by
  simp only [column_length_sq]
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hu i)

/-- Equation (5) holds for all finite real vector correlations with
unit-ball measurement vectors, including rectangular setting matrices. -/
theorem abs_value_le_spectral [DecidableEq I] [DecidableEq J] (g : Matrix I J ℝ)
    (u : I → K → ℝ) (v : J → K → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1) (hv : ∀ j, ∑ k, v j k ^ 2 ≤ 1) :
    |value g u v| ≤ ‖g‖ * Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J) := by
  let x := fun k => length (fun i => u i k)
  let y := fun k => length (fun j => v j k)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have hnorm : (∑ k, x k * y k) ≤ Real.sqrt ((Fintype.card I : ℝ) * Fintype.card J) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (column_length_sq_le u hu))
      (Real.sqrt_le_sqrt (column_length_sq_le v hv)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [value_eq_sum_pairings]
  calc
    _ ≤ ∑ k, |(fun i => u i k) ⬝ᵥ (g *ᵥ fun j => v j k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ‖g‖ * (x k * y k) :=
      Finset.sum_le_sum fun k _ => abs_pairing_rankOne_le g _ _
    _ = ‖g‖ * ∑ k, x k * y k := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

/-- When the unit Alice vectors and Bob vectors obey the column
singular-vector relation, the score is exactly its column gain times
the number of Alice settings. -/
theorem value_eq_of_column_gain (g : Matrix I J ℝ) (u : I → K → ℝ) (v : J → K → ℝ)
    (gain : ℝ) (hu : ∀ i, ∑ k, u i k ^ 2 = 1)
    (hcols : ∀ k i, (g *ᵥ fun j => v j k) i = gain * u i k) :
    value g u v = gain * Fintype.card I := by
  simp only [value_eq_sum_pairings, dotProduct, hcols]
  simp_rw [mul_left_comm _ gain, ← sq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hu]

end QatlibQuantumEntanglement.Papers.InvTsirel14
