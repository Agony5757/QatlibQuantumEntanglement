module

public import QatlibQuantumEntanglement.Papers.ChoiOptimal12.ChoiMatrix
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Lift
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary zero product vectors for generalized Choi maps

Ha and Kye, arXiv:1107.2720v1, Eqs. (1)–(2) and the vectors in the proof of Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChoiFamily11

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers.ChoiOptimal12

/-- The normalized witness with the source's order of the off-diagonal
computational labels. -/
noncomputable def sourceWitness (a b c : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1 / 6 : ℂ) • choiMatrix (a : ℂ) (c : ℂ) (b : ℂ)

/-- The positive parameter and both linear equalities in Eq. (2). -/
theorem boundary_parameter {a b c : ℝ} (ha : a < 1) (hc : 0 ≤ c)
    (hbc : b * c = (1 - a) ^ 2) :
    let t := c / (1 - a)
    0 < t ∧ a + b * t = 1 ∧ c + a * t = t := by
  have hδ : 0 < 1 - a := by linarith
  have hc' : 0 < c := by
    by_contra! h
    have hz : c = 0 := le_antisymm h hc
    rw [hz, mul_zero] at hbc
    exact (ne_of_gt (sq_pos_of_pos hδ)) hbc.symm
  refine ⟨div_pos hc' hδ, ?_, ?_⟩
  · rw [← mul_div_assoc, hbc, pow_two, mul_div_cancel_right₀ _ hδ.ne']
    ring
  · field_simp [hδ.ne']
    ring

/-- The first printed zero product vector is null when a+b+c=2. -/
theorem uniform_product_is_zero {a b c : ℝ} (hsum : a + b + c = 2) :
    let z := prodVec (fun _ : Fin 3 => 1) (fun _ : Fin 3 => 1)
    star z ⬝ᵥ (sourceWitness a b c *ᵥ z) = 0 := by
  have hsum' : (a : ℂ) + c + b = 2 := by
    rw [add_right_comm]
    exact_mod_cast hsum
  dsimp only
  have hz : prodVec (fun _ : Fin 3 => (1 : ℂ)) (fun _ : Fin 3 => (1 : ℂ)) =
      (fun _ : Fin 3 × Fin 3 => (1 : ℂ)) := by
    funext p
    simp [prodVec]
  have hstar : star (fun _ : Fin 3 × Fin 3 => (1 : ℂ)) = fun _ => 1 := by
    funext p
    simp
  rw [hz, hstar, sourceWitness, Matrix.smul_mulVec, dotProduct_smul,
    choiMatrix_uniform_product_expectation, hsum']
  norm_num

/-- The two local vectors labeled 4 in the source. -/
noncomputable def fourthProduct (t : ℝ) : Fin 3 × Fin 3 → ℂ :=
  prodVec ![0, (Real.sqrt t : ℂ), 1] ![0, (Real.sqrt t : ℂ), (t : ℂ)]

/-- The one displayed cubic expectation before using the boundary conditions. -/
theorem fourthProduct_expectation (a b c t : ℝ) (ht : 0 ≤ t) :
    star (fourthProduct t) ⬝ᵥ (sourceWitness a b c *ᵥ fourthProduct t) =
      (((b * t ^ 3 + 2 * (a - 1) * t ^ 2 + c * t) / 6 : ℝ) : ℂ) := by
  let r := Real.sqrt t
  have hr : (r : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht
  change star (prodVec ![0, (r : ℂ), 1] ![0, (r : ℂ), (t : ℂ)]) ⬝ᵥ
    (sourceWitness a b c *ᵥ prodVec ![0, (r : ℂ), 1] ![0, (r : ℂ), (t : ℂ)]) = _
  simp only [sourceWitness, Matrix.smul_mulVec, dotProduct_smul]
  norm_num [dotProduct, Matrix.mulVec, choiMatrix, prodVec, Fintype.sum_prod_type,
    Fin.sum_univ_three, Prod.mk.injEq, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_div]
  linear_combination (norm := ring_nf) ((b : ℂ) * (t : ℂ)^2 + (a : ℂ) *
      ((r : ℂ)^2 + (t : ℂ)) + (c : ℂ) - 2 * (t : ℂ)) * hr / 6

/-- In the interior of the parameter curve, the specific fourth product
vector has zero witness expectation, as in the proof of Theorem 1. -/
theorem fourthProduct_is_zero {a b c : ℝ} (ha : a < 1) (hc : 0 ≤ c)
    (hbc : b * c = (1 - a) ^ 2) :
    let t := c / (1 - a)
    star (fourthProduct t) ⬝ᵥ (sourceWitness a b c *ᵥ fourthProduct t) = 0 := by
  obtain ⟨ht, hb, hc⟩ := boundary_parameter ha hc hbc
  dsimp only
  rw [fourthProduct_expectation _ _ _ _ ht.le]
  have hz : b * (c / (1 - a)) ^ 3 + 2 * (a - 1) * (c / (1 - a)) ^ 2 +
      c * (c / (1 - a)) = 0 := by
    linear_combination (norm := ring_nf) (c / (1 - a)) ^ 2 * hb + (c / (1 - a)) * hc
  simp [hz]

end QatlibQuantumEntanglement.Papers.ChoiFamily11
