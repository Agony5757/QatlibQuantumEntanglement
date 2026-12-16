module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Trace pairings of operators and their partial transposes
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.PptPairing

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder MatrixOrder

variable {A B : Type*}

/-- Partial transpose on the same factor twice is the identity. -/
theorem partialTransposeRef_involutive (X : Matrix (A × B) (A × B) ℂ) :
    partialTransposeRef (partialTransposeRef X) = X := rfl

private theorem trace_mul_gram {I : Type*} [Fintype I] (C F : Matrix I I ℂ) :
    (Cᴴ * C * F).trace = (C * F * Cᴴ).trace := by
  rw [Matrix.mul_assoc Cᴴ C F, Matrix.trace_mul_comm Cᴴ (C * F)]

/-- The trace pairing of positive semidefinite operators is nonnegative. -/
theorem trace_mul_posSemidef_nonneg {I : Type*} [Fintype I]
    {D F : Matrix I I ℂ} (hD : D.PosSemidef) (hF : F.PosSemidef) : 0 ≤ (D * F).trace := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  change D = Cᴴ * C at hC
  rw [hC, trace_mul_gram]
  exact (hF.mul_mul_conjTranspose_same C).trace_nonneg

/-- Applying partial transpose to both factors preserves the trace pairing. -/
theorem trace_mul_partialTranspose [Fintype A] [Fintype B]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    (partialTransposeRef X * partialTransposeRef Y).trace = (X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    partialTransposeRef_apply]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, X (j, a) (i, b) * Y (i, b) (j, a) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, X (i, a) (j, b) * Y (j, b) (i, a) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- A positive definite operator pairs strictly positively with any
nonzero positive semidefinite operator. -/
theorem trace_mul_posDef_posSemidef {I : Type*} [Fintype I]
    {D F : Matrix I I ℂ} (hD : D.PosDef) (hF : F.PosSemidef) (hne : F ≠ 0) :
    0 < (D * F).trace := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.posSemidef.nonneg
  change D = Cᴴ * C at hC
  have hU : IsUnit C := by
    apply (Matrix.isUnit_iff_isUnit_det C).mpr
    have hd := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
    rw [hC, Matrix.det_mul] at hd
    exact isUnit_of_mul_isUnit_right hd
  have hUstar : IsUnit Cᴴ := hU.star
  have hCF := hF.mul_mul_conjTranspose_same C
  have htr : (D * F).trace = (C * F * Cᴴ).trace := by
    rw [hC, trace_mul_gram]
  rw [htr]
  refine lt_of_le_of_ne hCF.trace_nonneg (fun hz => hne ?_)
  have hz' := hCF.trace_eq_zero_iff.mp hz.symm
  calc
    F = (C⁻¹ * C) * F * (Cᴴ * (Cᴴ)⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det C).mp hU),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Cᴴ).mp hUstar), one_mul, mul_one]
    _ = C⁻¹ * (C * F * Cᴴ) * (Cᴴ)⁻¹ := by noncomm_ring
    _ = 0 := by rw [hz', mul_zero, zero_mul]

end QatlibQuantumEntanglement.Concepts.Separability.PptPairing
