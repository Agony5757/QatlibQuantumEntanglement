module

public import QatlibQuantumEntanglement.Papers.WitSurvey14.FlipWitness
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Finite projector constraints entering contextual Bell coefficient tables

ArXiv:2207.08850v3, the projector-event setting and the coefficient
table in Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.TightCtx22

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open QatlibQuantumEntanglement.Papers.WitSurvey14
open scoped Kronecker

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]

/-- Trace pairing of two projector events on a normalized finite
maximally entangled table, with one family of projectors transposed. -/
noncomputable def probability (P Q : Matrix I I ℂ) : ℂ :=
  (P*Q).trace / (Fintype.card I : ℂ)

/-- The normalized event pairing is the actual maximally entangled
Born trace with the first local effect transposed. -/
theorem probability_born (P Q : Matrix I I ℂ) :
    probability P Q = (maximallyEntangledProjector * (Pᵀ ⊗ₖ Q)).trace := by
  have ht : partialTransposeRef (Pᵀ ⊗ₖ Q) = P ⊗ₖ Q := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [partialTransposeRef_apply, Matrix.kroneckerMap_apply]
  rw [← trace_mul_partialTranspose, partialTranspose_maximallyEntangledProjector, ht,
    Matrix.smul_mul, Matrix.trace_smul, flip_trace_kronecker, probability,smul_eq_mul,div_eq_mul_inv,mul_comm]

omit [DecidableEq I] in
/-- Orthogonal projectors produce a zero joint event. -/
theorem orthogonal_probability (P Q : Matrix I I ℂ) (h : P*Q=0) :
    probability P Q = 0 := by simp [probability,h]

omit [DecidableEq I] in
/-- A projector has the same matching event as its normalized trace. -/
theorem projector_same_probability (P : Matrix I I ℂ) (h : P*P=P) :
    probability P P = P.trace / (Fintype.card I : ℂ) := by rw [probability,h]

/-- For a complete finite projective context, summing its events
recovers the original projector marginal exactly. -/
theorem complete_probability (P : Matrix I I ℂ) (Q : V → Matrix I I ℂ)
    (h : ∑ v, Q v=1) :
    ∑ v, probability P (Q v) = P.trace / (Fintype.card I : ℂ) := by
  simp only [probability,div_eq_mul_inv,← Finset.sum_mul,← Matrix.trace_sum,← Matrix.mul_sum,h,mul_one]

end QatlibQuantumEntanglement.Papers.TightCtx22
