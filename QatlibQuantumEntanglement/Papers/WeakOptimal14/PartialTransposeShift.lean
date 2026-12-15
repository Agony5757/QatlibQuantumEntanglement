module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The partial-transpose spectral threshold

Wang, Xu, Campbell and Severini, arXiv:1407.0870v3, §3, Theorem 1.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.WeakOptimal14

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A positive shifted partial transpose with a unit kernel direction
has its least eigenvalue at the shift. The conclusion is stated as the
exact set of scalar shifts for which the partial transpose is positive. -/
theorem partialTranspose_shift_posSemidef_iff
    (σ : Matrix (A × B) (A × B) ℂ) (c d : ℝ) (u : A × B → ℂ)
    (hu : star u ⬝ᵥ u = 1)
    (hPSD : (partialTransposeRef σ - (c : ℂ) • 1).PosSemidef)
    (hker : (partialTransposeRef σ - (c : ℂ) • 1) *ᵥ u = 0) :
    (partialTransposeRef σ - (d : ℂ) • 1).PosSemidef ↔ d ≤ c := by
  have hsplit : partialTransposeRef σ - (d : ℂ) • 1 =
      (partialTransposeRef σ - (c : ℂ) • 1) + ((c - d : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  constructor
  · intro h
    have hs := h.dotProduct_mulVec_nonneg u
    rw [hsplit, Matrix.add_mulVec, hker, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hu, smul_eq_mul, mul_one, Complex.zero_le_real] at hs
    exact sub_nonneg.mp hs
  · intro h
    rw [hsplit]
    exact hPSD.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h)))

end QatlibQuantumEntanglement.Papers.WeakOptimal14
