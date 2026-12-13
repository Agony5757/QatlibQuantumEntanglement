module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Finite normalized filters for Bell postselection

Masanes, arXiv:quant-ph/0512153v3, the preparation and postselection
step used in hidden nonlocality and distillability.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.DistillBell05

open Matrix
open scoped ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The unnormalized output on the successful local-filter branch. -/
def unnormalized (K : Matrix J I ℂ) (ρ : Matrix I I ℂ) : Matrix J J ℂ :=
  K*ρ*Kᴴ

/-- The normalized successful branch with its actual output trace. -/
noncomputable def postselect (K : Matrix J I ℂ) (ρ : Matrix I I ℂ) : Matrix J J ℂ :=
  ((unnormalized K ρ).trace)⁻¹ • unnormalized K ρ

/-- Successful filtering preserves positive semidefiniteness before
normalization, including at zero success weight. -/
theorem unnormalized_posSemidef (K : Matrix J I ℂ) (ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) : (unnormalized K ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same K

/-- Positive success trace gives a positive normalized conditional state. -/
theorem postselect_state (K : Matrix J I ℂ) (ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (s : ℝ) (hs : 0 < s)
    (hw : (unnormalized K ρ).trace = s) :
    (postselect K ρ).PosSemidef ∧ (postselect K ρ).trace=1 := by
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold postselect
  rw [hw]
  constructor
  · refine (unnormalized_posSemidef K ρ hρ).smul ?_
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hs.le)
  · rw [Matrix.trace_smul,hw,smul_eq_mul,inv_mul_cancel₀ hsC]

/-- The successful-branch normalization divides every Bell operator
expectation by the same success trace. -/
theorem postselect_expectation (K : Matrix J I ℂ) (ρ : Matrix I I ℂ) (O : Matrix J J ℂ) :
    (postselect K ρ*O).trace =
      (unnormalized K ρ*O).trace/(unnormalized K ρ).trace := by
  simp [postselect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

end QatlibQuantumEntanglement.Papers.DistillBell05
