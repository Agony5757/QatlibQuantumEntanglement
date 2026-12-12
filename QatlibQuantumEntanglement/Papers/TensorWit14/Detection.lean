module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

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
open scoped Kronecker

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

/-- The trace pairing between extended operators factors into the two ancillary
pairings and the original bipartite pairing. -/
theorem trace_extend_mul_extend [Fintype α] [Fintype ι] [Fintype κ] [Fintype β]
    (P S : Matrix α α ℂ) (W ρ : Matrix (ι × κ) (ι × κ) ℂ) (Q T : Matrix β β ℂ) :
    (extend P W Q * extend S ρ T).trace =
      (P * S).trace * (W * ρ).trace * (Q * T).trace := by
  have htrace (M : Matrix ((α × (ι × κ)) × β) ((α × (ι × κ)) × β) ℂ) :
      (M.submatrix regroup regroup).trace = M.trace := by
    exact Fintype.sum_equiv (regroup (α := α) (ι := ι) (κ := κ) (β := β)) _ _
      (fun _ => rfl)
  rw [extend_eq_submatrix, extend_eq_submatrix, Matrix.submatrix_mul_equiv, htrace, ← Matrix.mul_kronecker_mul,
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
