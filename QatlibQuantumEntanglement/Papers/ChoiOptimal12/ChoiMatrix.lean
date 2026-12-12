module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Test vectors for the generalized Choi matrix

Ha and Kye, arXiv:1204.6596v1, Eqs. (1)–(2). The displayed matrix
uses a cyclic convention in which the `c` diagonal follows `a` in
each of the three diagonal blocks.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChoiOptimal12

open Matrix
open scoped ComplexOrder

/-- The generalized Choi matrix in Eq. (2). -/
def choiMatrix (a b c : ℂ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q =>
    if p = q then
      if p.1 = p.2 then a else if p.2 = p.1 + 1 then c else b
    else if p.1 = p.2 ∧ q.1 = q.2 then -1 else 0

/-- The three correlated basis vectors summed with equal amplitudes. -/
def correlatedVector (p : Fin 3 × Fin 3) : ℂ :=
  if p.1 = p.2 then 1 else 0

/-- The correlated vector is an eigenvector of the Choi matrix
with eigenvalue `a - 2`. -/
theorem choiMatrix_mulVec_correlated (a b c : ℂ) :
    choiMatrix a b c *ᵥ correlatedVector = (a - 2) • correlatedVector := by
  funext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      choiMatrix, correlatedVector, Prod.mk.injEq] <;> ring

/-- In the range `a < 2`, the eigenvalue in the correlated subspace is
negative. This certifies failure of positivity of Eq. (2). -/
theorem choiMatrix_not_posSemidef_of_lt_two {a b c : ℝ} (ha : a < 2) :
    ¬ (choiMatrix (a : ℂ) (b : ℂ) (c : ℂ)).PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg correlatedVector
  rw [choiMatrix_mulVec_correlated] at hq
  have hr : 0 ≤ 3 * (a - 2) := by
    have hre := (Complex.le_def.mp hq).1
    norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, correlatedVector,
      Complex.sub_re] at hre ⊢
    linarith
  nlinarith

/-- The product of the two local uniform vectors has expectation
`3(a + b + c - 2)` before normalizing either vector. -/
theorem choiMatrix_uniform_product_expectation (a b c : ℂ) :
    (fun _ => (1 : ℂ)) ⬝ᵥ (choiMatrix a b c *ᵥ fun _ => (1 : ℂ)) =
      3 * (a + b + c - 2) := by
  norm_num [dotProduct, Matrix.mulVec, choiMatrix, Fintype.sum_prod_type,
    Fin.sum_univ_three, Prod.mk.injEq]
  ring

/-- Nonnegativity on every product vector implies the sum constraint
in Eq. (1). -/
theorem two_le_sum_of_block_positive {a b c : ℝ}
    (h : ∀ u v : Fin 3 → ℂ,
      let z := fun p : Fin 3 × Fin 3 => u p.1 * v p.2
      0 ≤ star z ⬝ᵥ (choiMatrix (a : ℂ) (b : ℂ) (c : ℂ) *ᵥ z)) :
    2 ≤ a + b + c := by
  have hq := h (fun _ => 1) (fun _ => 1)
  have hs : star (fun _ : Fin 3 × Fin 3 => (1 : ℂ)) = fun _ => 1 := by
    funext p
    simp
  simp only [one_mul, hs, choiMatrix_uniform_product_expectation] at hq
  have hre := (Complex.le_def.mp hq).1
  norm_num [Complex.mul_re, Complex.add_re, Complex.sub_re] at hre
  linarith

end QatlibQuantumEntanglement.Papers.ChoiOptimal12
