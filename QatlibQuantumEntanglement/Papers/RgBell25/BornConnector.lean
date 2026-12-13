module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Born evaluation of a finite connector

ArXiv:2503.03878v2, §II, Eqs. (1)–(2).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.RgBell25

open Matrix
open scoped Kronecker

/-- The operator row obtained by contracting the finite input legs. -/
def connectorRow {S I : Type*} [Fintype S] (c : S → ℂ)
    (M : S → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ s, c s • M s

/-- Evaluating the contracted operator row in the Born pairing gives
the same finite linear combination as applying the connector to the
input probabilities. The spectator effect is kept in either evaluation. -/
theorem born_connector {S I J : Type*} [Fintype S] [Fintype I] [Fintype J]
    (c : S → ℂ) (M : S → Matrix I I ℂ) (N : Matrix J J ℂ)
    (ρ : Matrix (I × J) (I × J) ℂ) :
    ((connectorRow c M ⊗ₖ N) * ρ).trace =
      ∑ s, c s * (((M s ⊗ₖ N) * ρ).trace) := by
  have h :
      (connectorRow c M ⊗ₖ N) = ∑ s, c s • (M s ⊗ₖ N) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [connectorRow, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [h, Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end QatlibQuantumEntanglement.Papers.RgBell25
