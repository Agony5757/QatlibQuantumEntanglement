module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic

/-!
# Finite tensor measurements as a commuting model

Junge et al., arXiv:1008.1142v1, §2.1 and Eqs. (3)–(4).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ConnesTsi10

open Matrix
open scoped Kronecker

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [DecidableEq A] [DecidableEq B]

/-- The two embedded finite tensor observables commute and their product
is exactly the tensor event used in the source's probability formula. -/
theorem tensor_event (E : Matrix A A ℂ) (F : Matrix B B ℂ) :
    (E ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ F) = E ⊗ₖ F ∧
    ((1 : Matrix A A ℂ) ⊗ₖ F) * (E ⊗ₖ (1 : Matrix B B ℂ)) = E ⊗ₖ F := by
  constructor <;> rw [← Matrix.mul_kronecker_mul] <;> simp

omit [Fintype A] [Fintype B] in
/-- The left family of projective effects remains complete under its
tensor embedding. -/
theorem left_complete (E : O → Matrix A A ℂ) (hE : ∑ o, E o = 1) :
    ∑ o, E o ⊗ₖ (1 : Matrix B B ℂ) = 1 := by
  calc
    (∑ o, E o ⊗ₖ (1 : Matrix B B ℂ)) = (∑ o, E o) ⊗ₖ (1 : Matrix B B ℂ) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    _ = 1 := by rw [hE, Matrix.one_kronecker_one]

omit [DecidableEq A] in
/-- Left multiplication relations, including orthogonality and idempotence,
are preserved by adjoining the right identity. -/
theorem left_multiplicative (E F : Matrix A A ℂ) :
    (E ⊗ₖ (1 : Matrix B B ℂ)) * (F ⊗ₖ (1 : Matrix B B ℂ)) = (E * F) ⊗ₖ 1 := by
  rw [← Matrix.mul_kronecker_mul, one_mul]

omit [DecidableEq B] in
/-- Right multiplication relations are preserved by adjoining the left
identity. -/
theorem right_multiplicative (E F : Matrix B B ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ E) * ((1 : Matrix A A ℂ) ⊗ₖ F) = 1 ⊗ₖ (E * F) := by
  rw [← Matrix.mul_kronecker_mul, one_mul]

omit [Fintype A] [Fintype B] in
/-- Hermitian effects remain Hermitian on both sides of the common
matrix space. -/
theorem embedded_adjoint (E : Matrix A A ℂ) (F : Matrix B B ℂ)
    (hE : Eᴴ = E) (hF : Fᴴ = F) :
    (E ⊗ₖ (1 : Matrix B B ℂ))ᴴ = E ⊗ₖ 1 ∧
      ((1 : Matrix A A ℂ) ⊗ₖ F)ᴴ = 1 ⊗ₖ F := by
  simp [Matrix.conjTranspose_kronecker, hE, hF]

omit [Fintype A] [Fintype B] in
/-- The right family is complete under its own tensor embedding. -/
theorem right_complete (F : O → Matrix B B ℂ) (hF : ∑ o, F o = 1) :
    ∑ o, (1 : Matrix A A ℂ) ⊗ₖ F o = 1 := by
  calc
    (∑ o, (1 : Matrix A A ℂ) ⊗ₖ F o) = (1 : Matrix A A ℂ) ⊗ₖ (∑ o, F o) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    _ = 1 := by rw [hF, Matrix.one_kronecker_one]

omit [Fintype O] in
/-- The same density gives identical finite tensor and sequential
commuting-event correlations after the embeddings. -/
theorem trace_event_eq (ρ : Matrix (A × B) (A × B) ℂ)
    (E : Matrix A A ℂ) (F : Matrix B B ℂ) :
    (ρ * (E ⊗ₖ F)).trace =
      (ρ * ((E ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ F))).trace := by
  rw [(tensor_event E F).1]

end QatlibQuantumEntanglement.Papers.ConnesTsi10
