module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The polygonal support bound for three-qubit product coordinates

Jafarizadeh, Akbari, Aghayar, Heshmati and Mahdian,
arXiv:0801.4953v1, §3.1 and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.Chessboard08

/-- The Appendix A polygonal support bound for the plus sign in the
second observable and the minus sign in the third. -/
theorem polygonal_product_bound
    (ax ay az bx bY bz cx cy cz : ℝ)
    (ha : ax ^ 2 + ay ^ 2 + az ^ 2 ≤ 1)
    (hb : bx ^ 2 + bY ^ 2 + bz ^ 2 ≤ 1)
    (hc : cx ^ 2 + cy ^ 2 + cz ^ 2 ≤ 1) :
    |az * bz * cz| + |ax * (bx * cx + bY * cy)| + |ay * (bx * cy - bY * cx)| ≤ 1 := by
  let a : Fin 3 → ℝ := ![|az|, |ax|, |ay|]
  let w : Fin 3 → ℝ := ![|bz * cz|, |bx * cx + bY * cy|, |bx * cy - bY * cx|]
  have hbxy : 0 ≤ bx ^ 2 + bY ^ 2 := by positivity
  have hcxy : 0 ≤ cx ^ 2 + cy ^ 2 := by positivity
  have hbc := mul_le_mul hb hc (by positivity : 0 ≤ cx ^ 2 + cy ^ 2 + cz ^ 2) (by norm_num : 0 ≤ (1 : ℝ))
  have hcross₁ := mul_nonneg (sq_nonneg bz) hcxy
  have hcross₂ := mul_nonneg hbxy (sq_nonneg cz)
  have hw : ∑ i, w i ^ 2 ≤ 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, sq_abs]
    nlinarith only [hbc, hcross₁, hcross₂]
  have ha' : ∑ i, a i ^ 2 ≤ 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, sq_abs]
    linarith only [ha]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a w
  have hsa : Real.sqrt (∑ i, a i ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt ha'
  have hsw : Real.sqrt (∑ i, w i ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hw
  have h := hcs.trans (mul_le_mul hsa hsw (Real.sqrt_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)))
  simpa [a, w, Fin.sum_univ_succ, abs_mul, mul_assoc, add_assoc] using h

end QatlibQuantumEntanglement.Papers.Chessboard08
