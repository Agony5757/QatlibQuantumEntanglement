module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Finite Born statistics under local isometries

ArXiv:1904.10042v4, §§2.2–3 and Fig. 3.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SelfReview19

open Matrix
open scoped Kronecker

/-- A rectangular isometry preserves the Born pairing when both operators
are embedded by the same isometry. -/
theorem trace_isometric_embedding {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (U : Matrix J I ℂ) (ρ E : Matrix I I ℂ) (hU : Uᴴ * U = 1) :
    ((U * ρ * Uᴴ) * (U * E * Uᴴ)).trace = (ρ * E).trace := by
  have hm : (U * ρ * Uᴴ) * (U * E * Uᴴ) = (U * ρ * E) * Uᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U (E * Uᴴ), hU, Matrix.one_mul]
  rw [hm, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U (ρ * E), hU, Matrix.one_mul]

/-- Independent local rectangular isometries preserve the full bipartite
Born pairing, including unequal input and output dimensions. -/
theorem local_born_invariance {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [DecidableEq I] [DecidableEq K]
    (U : Matrix J I ℂ) (V : Matrix L K ℂ) (ρ : Matrix (I × K) (I × K) ℂ)
    (A : Matrix I I ℂ) (B : Matrix K K ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    let W := U ⊗ₖ V
    ((W * ρ * Wᴴ) * ((U * A * Uᴴ) ⊗ₖ (V * B * Vᴴ))).trace =
      (ρ * (A ⊗ₖ B)).trace := by
  have hadj : (U ⊗ₖ V)ᴴ = Uᴴ ⊗ₖ Vᴴ := Matrix.conjTranspose_kronecker U V
  dsimp only
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← hadj]
  apply trace_isometric_embedding
  rw [hadj, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]

end QatlibQuantumEntanglement.Papers.SelfReview19
