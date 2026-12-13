module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Finite Born statistics of the conjugated network branch

ArXiv:2201.05032v1, Definition 2, Eq. (3) and the discussion of the
complex conjugation ambiguity.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.AllStatesNet22

open Matrix
open scoped Kronecker

private theorem transpose_tensor {I J : Type*} (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

/-- Simultaneous transposition of the global state and both local effects
preserves all finite bipartite Born pairings. For Hermitian matrices the
transpose is the entrywise complex conjugate. -/
theorem conjugated_born_pair {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Matrix (I × J) (I × J) ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (ρᵀ * (Aᵀ ⊗ₖ Bᵀ)).trace = (ρ * (A ⊗ₖ B)).trace := by
  rw [← transpose_tensor, Matrix.trace_transpose_mul]

/-- When the coordinated conjugation flag is ignored, mixing the original
and conjugated realizations keeps every Born statistic the same. -/
theorem forgotten_flag_born_pair {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Matrix (I × J) (I × J) ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) (α : ℝ) :
    α * (ρ * (A ⊗ₖ B)).trace.re + (1 - α) * (ρᵀ * (Aᵀ ⊗ₖ Bᵀ)).trace.re =
      (ρ * (A ⊗ₖ B)).trace.re := by
  rw [conjugated_born_pair]
  ring

end QatlibQuantumEntanglement.Papers.AllStatesNet22
