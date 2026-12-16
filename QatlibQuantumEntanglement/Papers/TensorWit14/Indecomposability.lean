module

public import QatlibQuantumEntanglement.Papers.TensorWit14.Detection
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs

/-!
# Indecomposability after tensor extension

Theorem 2 of [RutkowskiHorodecki2014] preserves indecomposability for
nonzero positive ancillary factors. Compression to fixed ancillary basis
vectors recovers a positive scalar multiple of the original witness.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TensorWit14

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {α ι κ β : Type*}

/-- A decomposable witness is a sum of a positive operator and the
first-subsystem partial transpose of another positive operator. -/
def IsDecomposable (W : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∃ X Y, Matrix.PosSemidef X ∧ Matrix.PosSemidef Y ∧ W = X + partialTransposeRef Y

private theorem exists_pos_diag [Fintype α] {P : Matrix α α ℂ}
    (hP : P.PosSemidef) (hP0 : P ≠ 0) : ∃ i, 0 < (P i i).re := by
  by_contra! h
  apply hP0
  apply hP.trace_eq_zero_iff.mp
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := Complex.nonneg_iff.mp (hP.diag_nonneg (i := i))
  exact Complex.ext (le_antisymm (h i) hi.1) hi.2.symm

private def fixedAncillas (a : α) (b : β) (p : ι × κ) : (α × ι) × (κ × β) :=
  ((a, p.1), (p.2, b))

/-- With nonzero positive ancillary factors, any positive-plus-partial-transpose
decomposition of the extension gives one of the original operator. -/
theorem decomposable_of_extend [Fintype α] [Fintype β]
    {P : Matrix α α ℂ} {W : Matrix (ι × κ) (ι × κ) ℂ} {Q : Matrix β β ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (h : IsDecomposable (extend P W Q)) : IsDecomposable W := by
  obtain ⟨a, ha⟩ := exists_pos_diag hP hP0
  obtain ⟨b, hb⟩ := exists_pos_diag hQ hQ0
  obtain ⟨X, Y, hX, hY, hEq⟩ := h
  let f : ι × κ → (α × ι) × (κ × β) := fixedAncillas a b
  let c : ℝ := (P a a).re * (Q b b).re
  have hc : 0 < c := mul_pos ha hb
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcinv : 0 ≤ ((c : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hc.le)
  have hpa : P a a = ((P a a).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hP.diag_nonneg (i := a))).2.symm
  have hqb : Q b b = ((Q b b).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hQ.diag_nonneg (i := b))).2.symm
  refine ⟨(c : ℂ)⁻¹ • X.submatrix f f, (c : ℂ)⁻¹ • Y.submatrix f f,
    (hX.submatrix f).smul hcinv, (hY.submatrix f).smul hcinv, ?_⟩
  ext1 p q
  have hentry := congrFun (congrFun hEq (f p)) (f q)
  change P a a * W p q * Q b b =
    X (f p) (f q) + Y (f (q.1, p.2)) (f (p.1, q.2)) at hentry
  change W p q = (c : ℂ)⁻¹ * X (f p) (f q) + (c : ℂ)⁻¹ * Y (f (q.1, p.2)) (f (p.1, q.2))
  have hscaled : (c : ℂ) * W p q =
    X (f p) (f q) + Y (f (q.1, p.2)) (f (p.1, q.2)) := by
    rw [← hentry, mul_right_comm (P a a), hpa, hqb, ← Complex.ofReal_mul]
  rw [← mul_add, ← hscaled, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

/-- A nonzero positive ancillary extension of an indecomposable operator
remains indecomposable, as in Theorem 2. -/
theorem extend_indecomposable [Fintype α] [Fintype β]
    {P : Matrix α α ℂ} {W : Matrix (ι × κ) (ι × κ) ℂ} {Q : Matrix β β ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hW : ¬ IsDecomposable W) : ¬ IsDecomposable (extend P W Q) :=
  fun h => hW (decomposable_of_extend hP hQ hP0 hQ0 h)

end QatlibQuantumEntanglement.Papers.TensorWit14
