module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QatlibQuantumEntanglement.Papers.SicWitness20.QubitMoments
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transpose in the isotropic SIC witness

Li, Lai, Liang, Fei and Wang, arXiv:2011.01705v1, Examples 1–2.
In the tight-frame moment model, the Choi operator uses a transpose
on one factor. The literal untransposed sum has a different
positivity property.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.SicWitness20

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder Kronecker

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The scalar in the SIC second-moment operator. -/
noncomputable def frameScale (I : Type*) [Fintype I] : ℂ :=
  ((((Fintype.card I : ℝ) * (Fintype.card I + 1))⁻¹ : ℝ) : ℂ)

/-- The isotropic mixture in Eq. (4). -/
noncomputable def isotropicState (α : ℝ) : Matrix (I × I) (I × I) ℂ :=
  (((1 - α) / (Fintype.card I : ℝ) ^ 2 : ℝ) : ℂ) • 1 +
    (α : ℂ) • maximallyEntangledProjector

/-- With the standard untransposed second tensor moment of a SIC, the
literal operator in Eq. (5) is positive semidefinite. -/
theorem untransposed_witness_posSemidef
    (P : K → Matrix I I ℂ)
    (hmoment : (∑ k, P k ⊗ₖ P k) =
      frameScale I • ((1 : Matrix (I × I) (I × I) ℂ) + QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip)) :
    ((2 * frameScale I) • (1 : Matrix (I × I) (I × I) ℂ) -
      ∑ k, P k ⊗ₖ P k).PosSemidef := by
  rw [hmoment]
  have heq : (2 * frameScale I) • (1 : Matrix (I × I) (I × I) ℂ) -
      frameScale I • (1 + QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip) = frameScale I • (1 - QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip) := by
    rw [smul_sub, smul_add, mul_comm 2, ← smul_smul, two_smul ℂ, smul_add]
    abel
  rw [heq]
  apply one_sub_flip_posSemidef.smul
  unfold frameScale
  rw [Complex.zero_le_real]
  positivity

private theorem transpose_moment [Nonempty I] (P : K → Matrix I I ℂ)
    (hmoment : (∑ k, P k ⊗ₖ P k) =
      frameScale I • ((1 : Matrix (I × I) (I × I) ℂ) + QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip)) :
    ∑ k, (P k).transpose ⊗ₖ P k =
      frameScale I • ((1 : Matrix (I × I) (I × I) ℂ) +
        (Fintype.card I : ℂ) • maximallyEntangledProjector) := by
  have hF : partialTransposeRef (QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip (I := I)) =
      (Fintype.card I : ℂ) • maximallyEntangledProjector := by
    have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hp := congrArg partialTransposeRef (partialTranspose_maximallyEntangledProjector (I := I))
    rw [partialTransposeRef_involutive] at hp
    have hscale (X : Matrix (I × I) (I × I) ℂ) (c : ℂ) :
        partialTransposeRef (c • X) = c • partialTransposeRef X := rfl
    rw [hscale] at hp
    rw [hp, smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hone : partialTransposeRef (1 : Matrix (I × I) (I × I) ℂ) = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [Matrix.one_apply, Prod.mk.injEq, eq_comm (a := k) (b := i)]
  have hl : partialTransposeRef (∑ k, P k ⊗ₖ P k) = ∑ k, (P k).transpose ⊗ₖ P k := by
    ext i j
    simp only [partialTransposeRef_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
  have hr : partialTransposeRef (frameScale I •
      ((1 : Matrix (I × I) (I × I) ℂ) + QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip)) =
        frameScale I • ((1 : Matrix (I × I) (I × I) ℂ) +
          (Fintype.card I : ℂ) • maximallyEntangledProjector) := by
    change frameScale I • (partialTransposeRef (1 : Matrix (I × I) (I × I) ℂ) +
      partialTransposeRef QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip) = _
    rw [hone, hF]
  rw [← hl, hmoment, hr]

/-- With one transposed factor in the second moment, the isotropic
expectation is negative precisely above the stated threshold. -/
theorem transposed_witness_detected_iff [Nonempty I]
    (hd : 1 < Fintype.card I) (P : K → Matrix I I ℂ)
    (hmoment : (∑ k, P k ⊗ₖ P k) =
      frameScale I • ((1 : Matrix (I × I) (I × I) ℂ) + QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip))
    (α : ℝ) :
    ((((2 * frameScale I) • (1 : Matrix (I × I) (I × I) ℂ) -
      ∑ k, (P k).transpose ⊗ₖ P k) * isotropicState α).trace.re < 0) ↔
      1 / (Fintype.card I + 1 : ℝ) < α := by
  have hdR : 1 < (Fintype.card I : ℝ) := by exact_mod_cast hd
  have hd0 : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hd1 : (Fintype.card I + 1 : ℝ) ≠ 0 := by positivity
  have heq :
      (((2 * frameScale I) • (1 : Matrix (I × I) (I × I) ℂ) -
        ∑ k, (P k).transpose ⊗ₖ P k) * isotropicState α).trace.re =
      (Fintype.card I - 1) * (1 - (Fintype.card I + 1) * α) /
        ((Fintype.card I : ℝ) ^ 2 * (Fintype.card I + 1)) := by
    rw [transpose_moment P hmoment]
    simp only [isotropicState, frameScale, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      maximallyEntangledProjector_mul_self, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, maximallyEntangledProjector_trace, Matrix.trace_one,
      Fintype.card_prod, Nat.cast_mul, smul_eq_mul]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re]
    field_simp [hd0, hd1]
    ring
  rw [heq, div_lt_iff₀ (by positivity), zero_mul]
  rw [div_lt_iff₀ (by positivity)]
  have hfac := sub_pos.mpr hdR
  constructor
  · intro h
    have hh := neg_of_mul_neg_right h hfac.le
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hfac (by linarith)


section TetrahedralMoment

open Qatlib.Concepts.ChannelTheory.Stinespring

/-- Tetrahedral qubit effects at the supplied Bloch scale. -/
noncomputable def tetraEffect (t : ℂ) (uv : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • (1 + t • ((tetra uv.1 uv.2 0 : ℂ) • pauliX +
    (tetra uv.1 uv.2 1 : ℂ) • pauliY + (tetra uv.1 uv.2 2 : ℂ) • pauliZ))

/-- The concrete tetrahedral family has the SIC second tensor moment when
the Bloch scale has square one third. -/
theorem tetraEffect_second_moment (t : ℂ) (ht : t ^ 2 = 1 / 3) :
    (∑ uv, tetraEffect t uv ⊗ₖ tetraEffect t uv) =
      frameScale (Fin 2) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [tetraEffect, tetra, frameScale, QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip,
      Matrix.one_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, pauliX, pauliY, pauliZ] <;>
    ring_nf <;> norm_num [ht]

end TetrahedralMoment

end QatlibQuantumEntanglement.Papers.SicWitness20
