module

public import QatlibQuantumEntanglement.Papers.SelfReview19.IsometricBornInvariance
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A finite purity obstruction to exact catalytic embezzlement

ArXiv:2509.05036v3, §2 and Definition 2 with Remark 2.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.InfEmbezzle25

open Matrix QatlibQuantumEntanglement.Papers.SelfReview19
open scoped Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- The purity trace of a finite reduction factorizes on independent
catalyst and target systems. -/
theorem tensor_purity (C : Matrix I I ℂ) (A : Matrix J J ℂ) :
    ((C ⊗ₖ A) * (C ⊗ₖ A)).trace = (C * C).trace * (A * A).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- Exact finite local unitary return of a nonzero-purity catalyst
leaves the target reduction's purity unchanged. -/
theorem target_purity_preserved (U : Matrix (I × J) (I × J) ℂ)
    (C : Matrix I I ℂ) (A B : Matrix J J ℂ)
    (hU : Uᴴ * U = 1) (hC : (C * C).trace ≠ 0)
    (hreturn : U * (C ⊗ₖ A) * Uᴴ = C ⊗ₖ B) :
    (A * A).trace = (B * B).trace := by
  have h := trace_isometric_embedding U (C ⊗ₖ A) (C ⊗ₖ A) hU
  rw [hreturn, tensor_purity, tensor_purity] at h
  exact mul_left_cancel₀ hC h.symm

/-- A target with different reduced purity cannot be exactly
embezzled while returning the finite catalyst as a product. -/
theorem exact_return_impossible (U : Matrix (I × J) (I × J) ℂ) (C : Matrix I I ℂ)
    (A B : Matrix J J ℂ) (hU : Uᴴ * U = 1) (hC : (C * C).trace ≠ 0)
    (hAB : (A * A).trace ≠ (B * B).trace) :
    U * (C ⊗ₖ A) * Uᴴ ≠ C ⊗ₖ B :=
  fun h => hAB (target_purity_preserved U C A B hU hC h)

end QatlibQuantumEntanglement.Papers.InfEmbezzle25
