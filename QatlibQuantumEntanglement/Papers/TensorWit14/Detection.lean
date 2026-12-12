module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Detection after tensor extension of an entanglement witness

Equation (3) of [RutkowskiHorodecki2014] places the two ancillary factors
on opposite sides of the original bipartite operator. A detected state
remains detected on adjoining auxiliary states with strictly positive
trace pairings.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TensorWit14

open Matrix
open scoped Kronecker ComplexOrder

variable {α ι κ β : Type*}

private def regroup : (α × ι) × (κ × β) ≃ (α × (ι × κ)) × β where
  toFun p := ((p.1.1, (p.1.2, p.2.1)), p.2.2)
  invFun q := ((q.1.1, q.1.2.1), (q.1.2.2, q.2))
  left_inv := by rintro ⟨⟨a, i⟩, k, b⟩; rfl
  right_inv := by rintro ⟨⟨a, i, k⟩, b⟩; rfl

/-- Tensor extension in the enlarged bipartition `(A' × A) × (B × B')`. -/
def extend (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ) :
    Matrix ((α × ι) × (κ × β)) ((α × ι) × (κ × β)) ℂ :=
  Matrix.of fun p q => P p.1.1 q.1.1 * W (p.1.2, p.2.1) (q.1.2, q.2.1) * Q p.2.2 q.2.2

private theorem extend_eq_submatrix (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ)
    (Q : Matrix β β ℂ) :
    extend P W Q = ((P ⊗ₖ W) ⊗ₖ Q).submatrix regroup regroup :=
  rfl

private theorem trace_regroup [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (M : Matrix ((α × (ι × κ)) × β) ((α × (ι × κ)) × β) ℂ) :
    (M.submatrix regroup regroup).trace = M.trace :=
  Fintype.sum_equiv (regroup (α := α) (ι := ι) (κ := κ) (β := β)) _ _ (fun _ => rfl)

/-- The trace of the extension is the product of the three input traces. -/
theorem trace_extend [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ) :
    (extend P W Q).trace = P.trace * W.trace * Q.trace := by
  rw [extend_eq_submatrix, trace_regroup, Matrix.trace_kronecker, Matrix.trace_kronecker]

/-- Tensor extension preserves Hermitian operators. -/
theorem extend_isHermitian
    (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ)
    (hP : P.IsHermitian) (hW : W.IsHermitian) (hQ : Q.IsHermitian) :
    (extend P W Q).IsHermitian := by
  change (extend P W Q).conjTranspose = extend P W Q
  rw [extend_eq_submatrix, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, hP.eq, hW.eq, hQ.eq]

/-- Tensor extension of a positive operator by positive ancillary operators
is positive in the enlarged bipartition. -/
theorem extend_posSemidef [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P : Matrix α α ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ)
    (hP : P.PosSemidef) (hρ : ρ.PosSemidef) (hQ : Q.PosSemidef) :
    (extend P ρ Q).PosSemidef := by
  rw [extend_eq_submatrix]
  exact ((hP.kronecker hρ).kronecker hQ).submatrix regroup

/-- The trace pairing between extended operators factors into the two ancillary
pairings and the original bipartite pairing. -/
theorem trace_extend_mul_extend [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P S : Matrix α α ℂ) (W ρ : Matrix (ι × κ) (ι × κ) ℂ) (Q T : Matrix β β ℂ) :
    (extend P W Q * extend S ρ T).trace =
      (P * S).trace * (W * ρ).trace * (Q * T).trace := by
  rw [extend_eq_submatrix, extend_eq_submatrix, Matrix.submatrix_mul_equiv, trace_regroup,
    ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_kronecker]

/-- The tensor extension has negative expectation on the extended input
whenever the input gives negative expectation for the original witness and
both ancillary trace pairings are positive real numbers. -/
theorem extend_detects [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P S : Matrix α α ℂ) (W ρ : Matrix (ι × κ) (ι × κ) ℂ) (Q T : Matrix β β ℂ)
    {a b : ℝ} (ha : (P * S).trace = (a : ℂ)) (hb : (Q * T).trace = (b : ℂ))
    (haPos : 0 < a) (hbPos : 0 < b) (hW : (W * ρ).trace.re < 0) :
    (extend P W Q * extend S ρ T).trace.re < 0 := by
  rw [trace_extend_mul_extend, ha, hb]
  simpa [Complex.mul_re, Complex.mul_im] using
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg haPos hW) hbPos

/-- A zero left ancillary operator makes the tensor extension zero. -/
theorem extend_zero_left (W : Matrix (ι × κ) (ι × κ) ℂ) (Q : Matrix β β ℂ) :
    extend (0 : Matrix α α ℂ) W Q = 0 := by
  simp [extend_eq_submatrix]

/-- A zero right ancillary operator makes the tensor extension zero. -/
theorem extend_zero_right (P : Matrix α α ℂ) (W : Matrix (ι × κ) (ι × κ) ℂ) :
    extend P W (0 : Matrix β β ℂ) = 0 := by
  simp [extend_eq_submatrix]

end QatlibQuantumEntanglement.Papers.TensorWit14
