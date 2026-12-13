module

public import QatlibQuantumEntanglement.Papers.ConstantSize23.MaxEntTraceReference

/-!
# Finite measurement-conditioned states in the ideal network

ArXiv:2312.04405v4, Eq. (6) and Theorem 2, in the canonical
maximally entangled reference branch.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.UnivScheme23

open Matrix
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers.ConstantSize23
open scoped Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The unnormalized remote operator produced by a measurement effect
on one half of the canonical maximally entangled state. -/
noncomputable def conditioned (E : Matrix I I ℂ) : Matrix I I ℂ :=
  ((Fintype.card I : ℂ)⁻¹) • Eᵀ

/-- The remote operator reproduces every local test Born probability
joint with the remote outcome. -/
theorem conditioned_born (M E : Matrix I I ℂ) :
    (maximallyEntangledProjector * (M ⊗ₖ E)).trace = (M * conditioned E).trace := by
  have h := born_trace M Eᵀ
  rw [Matrix.transpose_transpose] at h
  rw [h, conditioned, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

omit [DecidableEq I] in
/-- The unnormalized conditional state has the exact probability
weight determined by the normalized trace of the selected effect. -/
theorem conditioned_weight (E : Matrix I I ℂ) :
    (conditioned E).trace = (Fintype.card I : ℂ)⁻¹ * E.trace := by
  rw [conditioned, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]

/-- A complete measurement gives the original maximally mixed
remote state when its outcome is summed out. -/
theorem sum_conditioned {S : Type*} [Fintype S] (E : S → Matrix I I ℂ) (h : ∑ s, E s = 1) :
    (∑ s, conditioned (E s)) = ((Fintype.card I : ℂ)⁻¹) • (1 : Matrix I I ℂ) := by
  simp only [conditioned, ← Finset.smul_sum, ← Matrix.transpose_sum, h, Matrix.transpose_one]

end QatlibQuantumEntanglement.Papers.UnivScheme23
