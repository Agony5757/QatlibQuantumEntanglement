module

public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith

/-!
# The finite fidelity of independent network outputs against a product target

ArXiv:2010.07737v1, Eq. (3) and the two parallel-source reference state.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ExpNet20

open Matrix
open scoped ComplexOrder Kronecker
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing

/-- The finite overlap of the extracted operator with its positive target
projector, as in the pure-reference fidelity definition. -/
noncomputable def fidelity {I : Type*} [Fintype I] (ρ target : Matrix I I ℂ) : ℝ :=
  (ρ * target).trace.re

/-- An independent product output and product target give the exact
product of the two pure-reference fidelities. -/
theorem tensor_fidelity {I J : Type*} [Fintype I] [Fintype J]
    (ρ P : Matrix I I ℂ) (σ Q : Matrix J J ℂ)
    (hρ : ρ.PosSemidef) (hP : P.PosSemidef) :
    fidelity (ρ ⊗ₖ σ) (P ⊗ₖ Q) = fidelity ρ P * fidelity σ Q := by
  have h₁ := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hρ hP)).2
  unfold fidelity
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re, ← h₁, zero_mul, sub_zero]

/-- The product reaches fidelity one exactly when both independent
normalized overlaps reach one. -/
theorem tensor_fidelity_one_iff (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a*b=1 ↔ a=1 ∧ b=1 := by
  constructor
  · intro h
    have hab : a*b ≤ a := by simpa using mul_le_mul_of_nonneg_left hb' ha
    have hba : a*b ≤ b := by simpa using mul_le_mul_of_nonneg_right ha' hb
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl,rfl⟩
    exact one_mul 1

end QatlibQuantumEntanglement.Papers.ExpNet20
