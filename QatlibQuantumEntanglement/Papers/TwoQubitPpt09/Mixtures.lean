module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QatlibQuantumEntanglement.Papers.TwoQubitPpt09.BlochProducts
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Trace-norm bounds for extended Bloch tensors

The affine extension in [LiEtAl2025, Eq. (5)] respects normalized
mixtures. Appendix C.1 then bounds the trace norm of a separable
mixture by the two local coefficient bounds, even with different
local dimensions and parameter lengths.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumEntanglement.Papers.TwoQubitPpt09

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
private theorem rectangular_traceNorm_add_le (A B : Matrix m n ℂ) :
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
private theorem traceNorm_vecMulVec (x : m → ℂ) (y : n → ℂ) :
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

end TraceNorm

open scoped Kronecker

variable {ι κ p q r s X Y I : Type*}
  [Fintype ι] [Fintype κ] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
  [Fintype X] [Fintype Y] [Fintype I]

/-- The extended tensor of a normalized bipartite input, with the two
local trace normalizations prescribed by Eq. (4). -/
noncomputable def extendedOf [DecidableEq ι] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ) :
    Matrix (p ⊕ (q × X)) (r ⊕ (s × Y)) ℂ :=
  extended u v α β
    (fun i => a * (ρ * (O i ⊗ₖ (1 : Matrix κ κ ℂ))).trace)
    (fun j => b * (ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ P j)).trace)
    (Matrix.of fun i j => (a * b) * (ρ * (O i ⊗ₖ P j)).trace)

private theorem trace_pair_mixture
    (ρ : I → Matrix (ι × κ) (ι × κ) ℂ) (w : I → ℝ) (O : Matrix (ι × κ) (ι × κ) ℂ) :
    ((∑ i, (w i : ℂ) • ρ i) * O).trace = ∑ i, (w i : ℂ) * (ρ i * O).trace := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

omit [Fintype p] [Fintype q] [Fintype r] [Fintype s] [Fintype X] [Fintype Y] in
/-- Extended correlation respects mixtures with weights summing to one,
including the constant upper-left block of Eq. (5). -/
theorem extendedOf_mix [DecidableEq ι] [DecidableEq κ]
    (ρ : I → Matrix (ι × κ) (ι × κ) ℂ) (w : I → ℝ) (hw : ∑ i, w i = 1)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ) :
    extendedOf (∑ i, (w i : ℂ) • ρ i) O P a b u v α β =
      ∑ i, (w i : ℂ) • extendedOf (ρ i) O P a b u v α β := by
  have hwC : (∑ i, (w i : ℂ)) = 1 := by rw [← Complex.ofReal_sum, hw, Complex.ofReal_one]
  ext1 j k
  cases j <;> cases k <;>
    simp only [extendedOf, extended, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, trace_pair_mixture]
  · rw [← Finset.sum_mul, hwC, one_mul]
  all_goals
    simp only [Finset.mul_sum, Finset.sum_mul]
    congr 1
    funext i
    ring

/-- Squared Euclidean length of the augmented local coefficient vector
in Appendix C.1. -/
theorem augmented_sum_normSq (u : p → ℂ) (α : q → ℂ) (x : X → ℂ) :
    (∑ i, Complex.normSq (augmented u α x i)) =
      (∑ i, Complex.normSq (u i)) + (∑ i, Complex.normSq (α i)) *
        (∑ i, Complex.normSq (x i)) := by
  simp only [Fintype.sum_sum_type, augmented, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

omit [Fintype I] in
private theorem traceNorm_sum_le [DecidableEq p] [DecidableEq q] [DecidableEq X]
    [DecidableEq r] [DecidableEq s] [DecidableEq Y]
    (T : I → Matrix (p ⊕ (q × X)) (r ⊕ (s × Y)) ℂ) (S : Finset I) :
    (∑ i ∈ S, T i).traceNorm ≤ ∑ i ∈ S, (T i).traceNorm := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rectangular_traceNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

/-- The weighted trace-norm bound of Appendix C.1 for a separable mixture.
The local upper bounds enter as bounds on the squared lengths of each
local Bloch coefficient vector. -/
theorem extendedOf_separable_traceNorm_le
    [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [DecidableEq q] [DecidableEq X]
    [DecidableEq r] [DecidableEq s] [DecidableEq Y]
    (A : I → Matrix ι ι ℂ) (B : I → Matrix κ κ ℂ)
    (hA : ∀ i, (A i).trace = 1) (hB : ∀ i, (B i).trace = 1)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (O : X → Matrix ι ι ℂ) (P : Y → Matrix κ κ ℂ) (a b : ℂ)
    (u : p → ℂ) (v : r → ℂ) (α : q → ℂ) (β : s → ℂ)
    (L R : ℝ)
    (hL : ∀ i, ∑ j, Complex.normSq (a * (A i * O j).trace) ≤ L)
    (hR : ∀ i, ∑ j, Complex.normSq (b * (B i * P j).trace) ≤ R) :
    (extendedOf (∑ i, (w i : ℂ) • (A i ⊗ₖ B i)) O P a b u v α β).traceNorm ≤
      Real.sqrt ((∑ i, Complex.normSq (u i)) + (∑ i, Complex.normSq (α i)) * L) *
        Real.sqrt ((∑ i, Complex.normSq (v i)) + (∑ i, Complex.normSq (β i)) * R) := by
  let L' := Real.sqrt ((∑ i, Complex.normSq (u i)) + (∑ i, Complex.normSq (α i)) * L)
  let R' := Real.sqrt ((∑ i, Complex.normSq (v i)) + (∑ i, Complex.normSq (β i)) * R)
  change _ ≤ L' * R'
  rw [extendedOf_mix _ w hw]
  have hproduct (i : I) :
      (extendedOf (A i ⊗ₖ B i) O P a b u v α β).traceNorm ≤ L' * R' := by
    rw [extendedOf, extended_product (A i) (B i) (hA i) (hB i), traceNorm_vecMulVec,
      augmented_sum_normSq, augmented_sum_normSq]
    exact mul_le_mul
      (Real.sqrt_le_sqrt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hL i)
        (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (α k)))))
      (Real.sqrt_le_sqrt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hR i)
        (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (β k)))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (traceNorm_sum_le _ Finset.univ).trans ?_
  calc
    _ ≤ ∑ i, w i * (L' * R') := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
      exact mul_le_mul_of_nonneg_left (hproduct i) (hw0 i)
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

end QatlibQuantumEntanglement.Papers.TwoQubitPpt09
