module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing

/-!
# Trace pairing of decomposable operators with PPT states
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.Decomposable

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A sum of a positive operator and a partially transposed positive
operator has nonnegative trace pairing with every PPT operator. -/
theorem trace_nonnegative_of_ppt {P Q ρ : Matrix (A × B) (A × B) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hρ : ρ.PosSemidef)
    (hΓ : (partialTransposeRef ρ).PosSemidef) :
    0 ≤ ((P + partialTransposeRef Q) * ρ).trace := by
  rw [Matrix.add_mul, Matrix.trace_add, ← trace_mul_partialTranspose (partialTransposeRef Q) ρ,
    partialTransposeRef_involutive]
  exact add_nonneg (trace_mul_posSemidef_nonneg hP hρ) (trace_mul_posSemidef_nonneg hQ hΓ)

end QatlibQuantumEntanglement.Concepts.Separability.Decomposable
