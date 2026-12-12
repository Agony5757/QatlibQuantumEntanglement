module

public import QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers
public import QatlibQuantumEntanglement.Concepts.Separability.PptPairing

/-!
# PPT-definite operators at every copy count

Li, Wang and Duan, arXiv:1702.00231v2, Lemma 3 and Eq. (1).
A positive definite partial transpose stays positive definite under
grouped tensor powers. Its trace pairing with the positive partial
transpose of a nonzero PPT effect is strictly positive.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptIndist17

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers
open QatlibQuantumEntanglement.Concepts.Separability.PptPairing
open scoped ComplexOrder

variable {A B : Type*}

/-- A PPT-definite operator is positive semidefinite and has positive
definite partial transpose. -/
def PptDefinite (X : Matrix (A × B) (A × B) ℂ) : Prop :=
  X.PosSemidef ∧ (partialTransposeRef X).PosDef

/-- PPT definiteness is preserved by every tensor power across the
grouped bipartition in Lemma 3. -/
theorem pptDefinite_tensorPower [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : PptDefinite X) (n : ℕ) :
    PptDefinite (tensorPower X n) := by
  refine ⟨tensorPower_posSemidef hX.1 n, ?_⟩
  rw [partialTranspose_tensorPower]
  exact tensorPower_posDef hX.2 n

/-- Equation (1). A nonzero effect with a positive partial transpose
pairs strictly positively with any grouped power of a PPT-definite
operator. -/
theorem positive_pairing_tensorPower [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : PptDefinite X) (n : ℕ)
    {E : Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ}
    (hE : (partialTransposeRef E).PosSemidef) (hne : E ≠ 0) :
    0 < (tensorPower X n * E).trace := by
  rw [← trace_mul_partialTranspose]
  refine trace_mul_posDef_posSemidef (pptDefinite_tensorPower hX n).2 hE fun hz => ?_
  apply hne
  have h := congrArg partialTransposeRef hz
  ext p q
  simpa [partialTransposeRef_apply] using congrFun (congrFun h p) q

/-- The zero-pairing obstruction used in Lemma 3. A PPT effect
orthogonal to the supported tensor power must be zero. -/
theorem effect_eq_zero_of_zero_pairing_tensorPower [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : PptDefinite X) (n : ℕ)
    {E : Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ}
    (hE : (partialTransposeRef E).PosSemidef) (hzero : (tensorPower X n * E).trace = 0) :
    E = 0 := by
  by_contra! hne
  exact (positive_pairing_tensorPower hX n hE hne).ne' hzero

end QatlibQuantumEntanglement.Papers.PptIndist17
