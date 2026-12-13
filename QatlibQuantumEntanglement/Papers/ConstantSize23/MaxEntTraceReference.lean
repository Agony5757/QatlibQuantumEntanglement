module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The normalized trace in the ideal maximally entangled strategy

ArXiv:2306.13498v2, §§2.2 and 3–4.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConstantSize23

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A transpose-paired Born expectation on the finite canonical
maximally entangled state is the normalized matrix trace. -/
theorem born_trace (A B : Matrix I I ℂ) :
    (maximallyEntangledProjector * (A ⊗ₖ Bᵀ)).trace =
      (Fintype.card I : ℂ)⁻¹ * (A * B).trace := by
  rw [maximallyEntangledProjector, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  change (∑ i : I × I, ∑ j : I × I,
    ((if i.1 = i.2 then 1 else 0) *
      star (if j.1 = j.2 then 1 else 0)) * (A j.1 i.1 * B i.2 j.2)) =
    ∑ i, ∑ j, A i j * B j i
  simp only [Fintype.sum_prod_type]
  have hj (i₁ i₂ j₁ : I) :
      (∑ j₂ : I, ((if i₁ = i₂ then (1 : ℂ) else 0) *
        star (if j₁ = j₂ then 1 else 0)) * (A j₁ i₁ * B i₂ j₂)) =
        (if i₁ = i₂ then 1 else 0) * (A j₁ i₁ * B i₂ j₁) := by
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j₂ _ hn
      simp [Ne.symm hn]
    · simp
  simp_rw [hj]
  have hi (i₁ : I) :
      (∑ i₂ : I, ∑ j₁ : I, (if i₁ = i₂ then (1 : ℂ) else 0) *
        (A j₁ i₁ * B i₂ j₁)) = ∑ j₁, A j₁ i₁ * B i₁ j₁ := by
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₂ _ hn
      simp [Ne.symm hn]
    · simp
  simp_rw [hi]
  exact Finset.sum_comm

/-- Identical transpose-paired projective measurements have no unequal
outcomes. Each equal outcome has probability equal to its normalized trace. -/
theorem matching_pvm {O : Type*} [DecidableEq O] (P : O → Matrix I I ℂ)
    (hsq : ∀ a, P a * P a = P a) (horth : ∀ a b, a ≠ b → P a * P b = 0) (a b : O) :
    (maximallyEntangledProjector * (P a ⊗ₖ (P b)ᵀ)).trace =
      if a = b then (Fintype.card I : ℂ)⁻¹ * (P a).trace else 0 := by
  rw [born_trace]
  split_ifs with h
  · subst b
    rw [hsq]
  · rw [horth a b h, Matrix.trace_zero, mul_zero]

end QatlibQuantumEntanglement.Papers.ConstantSize23
