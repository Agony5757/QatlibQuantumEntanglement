module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rectangular trace norms in bipartite criteria
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm

open Matrix
open scoped ComplexOrder

section TraceNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private def inlMatrix : Matrix (m ⊕ n) m ℂ := Matrix.fromRows 1 0

private def inrMatrix : Matrix (m ⊕ n) n ℂ := Matrix.fromRows 0 1

omit [DecidableEq n] in
private theorem inlMatrix_iso : (inlMatrix (m := m) (n := n)).Isometry := by
  change inlMatrix.conjTranspose * inlMatrix = _
  rw [inlMatrix, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp

omit [DecidableEq m] in
private theorem inrMatrix_iso : (inrMatrix (m := m) (n := n)).Isometry := by
  change inrMatrix.conjTranspose * inrMatrix = _
  rw [inrMatrix, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp

/-- The trace norm satisfies the triangle inequality on rectangular complex matrices. -/
theorem rectangular_traceNorm_add_le (A B : Matrix m n ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  let L : Matrix (m ⊕ n) m ℂ := inlMatrix
  let R : Matrix (m ⊕ n) n ℂ := inrMatrix
  have hiso (X : Matrix m n ℂ) : (L * X * R.conjTranspose).traceNorm = X.traceNorm := by
    calc
      _ = (L * X).traceNorm := by
        apply Matrix.traceNorm_isometry_right
        convert (inrMatrix_iso (m := m) (n := n))
      _ = X.traceNorm := by
        apply Matrix.traceNorm_isometry_left
        convert (inlMatrix_iso (m := m) (n := n))
  rw [← hiso (A + B), ← hiso A, ← hiso B, Matrix.mul_add, Matrix.add_mul]
  exact Matrix.traceNorm_add_le _ _

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem sum_normSq_pos {x : m → ℂ} (hx : x ≠ 0) :
    0 < ∑ i, Complex.normSq (x i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem scaled_column_iso (x : m → ℂ) (hx : x ≠ 0) :
    let a := Real.sqrt (∑ i, Complex.normSq (x i))
    (Matrix.of fun (i : m) (_ : Unit) => (a : ℂ)⁻¹ * x i).Isometry := by
  dsimp only
  let a := Real.sqrt (∑ i, Complex.normSq (x i))
  have ha : 0 < a := Real.sqrt_pos.2 (sum_normSq_pos hx)
  have hasq : a ^ 2 = ∑ i, Complex.normSq (x i) :=
    Real.sq_sqrt (sum_normSq_pos hx).le
  let M : Matrix m Unit ℂ := Matrix.of fun i _ => (a : ℂ)⁻¹ * x i
  change M.conjTranspose * M = 1
  ext1 i j
  have hs : (∑ k, star (x k) * x k) = ((∑ k, Complex.normSq (x k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    exact Complex.mul_conj (x i)
  have ht : (M.conjTranspose * M) i j = ((a : ℂ)⁻¹)^2 * ∑ k, star (x k) * x k := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change star ((a : ℂ)⁻¹ * x k) * ((a : ℂ)⁻¹ * x k) = _
    rw [star_mul, star_inv₀, show star (a : ℂ) = (a : ℂ) from Complex.conj_ofReal a]
    ring
  rw [ht, hs, ← hasq, Complex.ofReal_pow, ← mul_pow]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [inv_mul_cancel₀ ha0, one_pow]
  simp

omit [DecidableEq m] [DecidableEq n] in
/-- The trace norm of a rank-one outer product is the product of the
Euclidean lengths of its two factors. -/
theorem traceNorm_vecMulVec (x : m → ℂ) (y : n → ℂ) :
    (Matrix.vecMulVec x y).traceNorm =
      Real.sqrt (∑ i, Complex.normSq (x i)) * Real.sqrt (∑ j, Complex.normSq (y j)) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    have h : Matrix.vecMulVec x (0 : n → ℂ) = 0 := by
      ext1 i j
      simp [Matrix.vecMulVec]
    simp [h]
  let a := Real.sqrt (∑ i, Complex.normSq (x i))
  let b := Real.sqrt (∑ j, Complex.normSq (y j))
  let U : Matrix m Unit ℂ := Matrix.of fun i _ => (a : ℂ)⁻¹ * x i
  let V : Matrix n Unit ℂ := Matrix.of fun j _ => (b : ℂ)⁻¹ * star (y j)
  have hbStar : Real.sqrt (∑ j, Complex.normSq ((star y) j)) = b := by
    simp [b, Complex.normSq_conj]
  have hyStar : star y ≠ 0 := by simpa using hy
  have hu : U.Isometry := scaled_column_iso x hx
  have hv : V.Isometry := by
    have h := scaled_column_iso (star y) hyStar
    dsimp only at h
    rw [hbStar] at h
    exact h
  have ha0 : (a : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (sum_normSq_pos hx)).ne'
  have hb0 : (b : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (sum_normSq_pos hy)).ne'
  have hfactor :
      Matrix.vecMulVec x y = U * (((a * b : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) * V.conjTranspose := by
    ext1 i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_unique, default, Complex.ofReal_mul]
    change _ = ((a : ℂ) * (b : ℂ)) * ((a : ℂ)⁻¹ * x i) * star ((b : ℂ)⁻¹ * star (y j))
    rw [star_mul, star_inv₀, show star (b : ℂ) = (b : ℂ) from Complex.conj_ofReal b, star_star]
    field_simp
  have hnormV : (U * (((a * b : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) * V.conjTranspose).traceNorm =
      (U * (((a * b : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).traceNorm := by
    apply Matrix.traceNorm_isometry_right
    convert hv
  have hnormU : (U * (((a * b : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).traceNorm =
      (((a * b : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)).traceNorm := by
    apply Matrix.traceNorm_isometry_left
    convert hu
  have hunit : (1 : Matrix Unit Unit ℂ).traceNorm = 1 := by
    have hpos : (1 : Matrix Unit Unit ℂ).PosSemidef := Matrix.PosSemidef.one
    simpa [Matrix.trace_one] using congrArg Complex.re hpos.traceNorm_eq_trace
  rw [hfactor, hnormV, hnormU, Matrix.traceNorm_smul, hunit]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, a, b, Real.sqrt_nonneg]

/-- The rectangular trace-norm triangle inequality for finite sums. -/
theorem rectangular_traceNorm_sum_le {I : Type*} (T : I → Matrix m n ℂ) (S : Finset I) :
    (∑ i ∈ S, T i).traceNorm ≤ ∑ i ∈ S, (T i).traceNorm := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rectangular_traceNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

end TraceNorm

/-- Adding zero rows and columns above and to the left preserves the trace norm. -/
theorem traceNorm_zeroPadded {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    (Matrix.fromBlocks (0 : Matrix p q ℂ) (0 : Matrix p n ℂ) (0 : Matrix m q ℂ) A).traceNorm =
      A.traceNorm := by
  let L : Matrix (p ⊕ m) m ℂ := inrMatrix
  let R : Matrix (q ⊕ n) n ℂ := inrMatrix
  have h : L * A * R.conjTranspose = Matrix.fromBlocks 0 0 0 A := by
    simp [L, R, inrMatrix, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose]
    ext i j
    cases i <;> cases j <;> simp
  rw [← h]
  calc
    _ = (L * A).traceNorm := by
      apply Matrix.traceNorm_isometry_right
      convert (inrMatrix_iso (m := q) (n := n))
    _ = A.traceNorm := by
      apply Matrix.traceNorm_isometry_left
      convert (inrMatrix_iso (m := p) (n := m))

end QatlibQuantumEntanglement.Concepts.Separability.RectangularTraceNorm
