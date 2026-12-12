module

public import QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
import Mathlib.Tactic.Positivity

/-!
# Mirroring the partial transpose of the maximally entangled state

Bera, Bae, Hiesmayr and Chruściński, arXiv:2212.14820v1,
Proposition 3 and Eqs. (22)–(23).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.MirrorOptimal22

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Equation (22): mirroring the partial transpose of the maximally
entangled projector at 1/d gives a positive operator. -/
theorem maximallyEntangled_mirror_posSemidef :
    (((Fintype.card I : ℂ)⁻¹) • (1 : Matrix (I × I) (I × I) ℂ) -
      partialTransposeRef maximallyEntangledProjector).PosSemidef := by
  rw [partialTranspose_maximallyEntangledProjector, ← smul_sub]
  apply one_sub_flip_posSemidef.smul
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
  positivity

/-- The mirrored operator vanishes on each matching computational product
ket, so the advertised upper product expectation is attained. -/
theorem maximallyEntangled_mirror_annihilates (i : I) :
    (((Fintype.card I : ℂ)⁻¹) • (1 : Matrix (I × I) (I × I) ℂ) -
      partialTransposeRef maximallyEntangledProjector) *ᵥ Pi.single (i, i) 1 = 0 := by
  rw [partialTranspose_maximallyEntangledProjector, ← smul_sub]
  ext p
  rw [Matrix.mulVec_single_one]
  simp [Matrix.one_apply, QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair.flip]


/-- In a nonempty dimension the mirror of Eq. (22) is singular, since it
annihilates a computational product ket. -/
theorem maximallyEntangled_mirror_not_posDef (i : I) :
    ¬ (((Fintype.card I : ℂ)⁻¹) • (1 : Matrix (I × I) (I × I) ℂ) -
      partialTransposeRef maximallyEntangledProjector).PosDef := by
  intro hp
  have hnonzero : (Pi.single (i, i) (1 : ℂ) : I × I → ℂ) ≠ 0 := by
    simp
  have hq := hp.dotProduct_mulVec_pos hnonzero
  rw [maximallyEntangled_mirror_annihilates i, dotProduct_zero] at hq
  exact lt_irrefl _ hq

end QatlibQuantumEntanglement.Papers.MirrorOptimal22
