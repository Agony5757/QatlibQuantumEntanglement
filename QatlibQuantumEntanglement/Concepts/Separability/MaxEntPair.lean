module

public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Maximally entangled projectors and the flip
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The flip exchanging the two equally sized tensor factors. -/
def flip : Matrix (I × I) (I × I) ℂ := fun p q => if p = q.swap then 1 else 0

/-- The matrix of the normalized maximally entangled state's projector. -/
noncomputable def maximallyEntangledProjector : Matrix (I × I) (I × I) ℂ :=
  ((Fintype.card I : ℂ)⁻¹) • pureState (fun p : I × I => if p.1 = p.2 then 1 else 0)

omit [Fintype I] in
private theorem flip_adjoint : (flip (I := I))ᴴ = flip := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [flip, Matrix.conjTranspose_apply, Prod.mk.injEq, and_comm, eq_comm]

private theorem flip_square : flip (I := I) * flip = 1 := by
  ext a b
  simp only [Matrix.mul_apply, flip, Matrix.one_apply]
  have h (p : I × I) : a = p.swap ↔ p = a.swap := Prod.swap_eq_iff_eq_swap.symm.trans eq_comm
  simp only [h, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', Prod.swap_inj]

/-- The flip formula from the maximally entangled example. -/
theorem partialTranspose_maximallyEntangledProjector :
    partialTransposeRef (maximallyEntangledProjector (I := I)) =
      ((Fintype.card I : ℂ)⁻¹) • flip := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [maximallyEntangledProjector, flip, pureState, Matrix.vecMulVec_apply, Prod.mk.injEq,
    eq_comm (a := c) (b := b), ← ite_and]

/-- The complement of the flip is positive semidefinite. -/
theorem one_sub_flip_posSemidef : (1 - flip (I := I)).PosSemidef := by
  have hgram : (1 - flip (I := I))ᴴ * (1 - flip) = (2 : ℂ) • (1 - flip) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, flip_adjoint, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, flip_square]
    simp [two_smul ℂ]
    abel
  have hp : (1 - flip (I := I)).PosSemidef := by
    have hs := (Matrix.posSemidef_conjTranspose_mul_self (1 - flip (I := I))).smul
      (a := (1 / 2 : ℂ)) (by norm_num [Complex.le_def])
    rw [hgram, smul_smul] at hs
    norm_num at hs
    exact hs
  exact hp


private def diagonalAmplitude (p : I × I) : ℂ := if p.1 = p.2 then 1 else 0

private theorem diagonalAmplitude_dot :
    star (diagonalAmplitude (I := I)) ⬝ᵥ diagonalAmplitude = (Fintype.card I : ℂ) := by
  simp [dotProduct, diagonalAmplitude, Fintype.sum_prod_type, apply_ite]

/-- In a nonempty dimension the maximally entangled projector has trace one. -/
theorem maximallyEntangledProjector_trace [Nonempty I] :
    (maximallyEntangledProjector (I := I)).trace = 1 := by
  have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold maximallyEntangledProjector
  change (((Fintype.card I : ℂ)⁻¹) • pureState (diagonalAmplitude (I := I))).trace = 1
  rw [Matrix.trace_smul, pureState, Matrix.trace_vecMulVec, dotProduct_comm,
    diagonalAmplitude_dot, smul_eq_mul, inv_mul_cancel₀ hd]

/-- The normalized maximally entangled projector is idempotent. -/
theorem maximallyEntangledProjector_mul_self [Nonempty I] :
    maximallyEntangledProjector (I := I) * maximallyEntangledProjector =
      maximallyEntangledProjector := by
  have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let v := diagonalAmplitude (I := I)
  let c := (Fintype.card I : ℂ)
  change (c⁻¹ • pureState v) * (c⁻¹ • pureState v) = c⁻¹ • pureState v
  rw [Matrix.smul_mul, Matrix.mul_smul, pureState,
    Matrix.vecMulVec_mul_vecMulVec, diagonalAmplitude_dot, Matrix.vecMulVec_smul, smul_smul, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]

end QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
