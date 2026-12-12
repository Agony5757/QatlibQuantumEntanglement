module

public import QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers

/-!
# PPT under tensor powers

The bipartition in Beigi and Shor, arXiv:0902.1806v2, §III, places all
copies of the first subsystem on one side and all second subsystems
on the other. Positivity and normalization are preserved by this regrouping.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.PptApprox09

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open scoped ComplexOrder Kronecker

variable {A B : Type*}

/-- Separate the first bipartite copy from the remaining copies. -/
abbrev copyEquiv (n : ℕ) :
    ((Fin (n + 1) → A) × (Fin (n + 1) → B)) ≃
      (A × B) × ((Fin n → A) × (Fin n → B)) :=
  Concepts.Separability.GroupedPowers.copyEquiv n

/-- Tensor powers in the grouped bipartition of the source. -/
abbrev tensorPower (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ :=
  Concepts.Separability.GroupedPowers.tensorPower X n

/-- Transposition on all first subsystems is the tensor power of the
single-copy partial transpose. -/
theorem partialTranspose_tensorPower (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    partialTransposeRef (tensorPower X n) = tensorPower (partialTransposeRef X) n :=
  Concepts.Separability.GroupedPowers.partialTranspose_tensorPower X n

variable [Fintype A] [Fintype B]

/-- Positivity is preserved by taking any number of copies. -/
theorem tensorPower_posSemidef {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.PosSemidef) (n : ℕ) : (tensorPower X n).PosSemidef :=
  Concepts.Separability.GroupedPowers.tensorPower_posSemidef hX n

/-- The trace of a grouped tensor power is the corresponding scalar power. -/
theorem trace_tensorPower (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    (tensorPower X n).trace = X.trace ^ n :=
  Concepts.Separability.GroupedPowers.trace_tensorPower X n

/-- The tensor powers used in §III are normalized PPT states in the
grouped bipartition whenever the input is a normalized PPT state. -/
theorem ppt_density_tensorPower {X : Matrix (A × B) (A × B) ℂ}
    (hX : X.PosSemidef) (htrace : X.trace = 1) (hppt : (partialTransposeRef X).PosSemidef)
    (n : ℕ) :
    (tensorPower X n).PosSemidef ∧ (tensorPower X n).trace = 1 ∧
      (partialTransposeRef (tensorPower X n)).PosSemidef := by
  rw [trace_tensorPower, htrace, one_pow, partialTranspose_tensorPower]
  exact ⟨tensorPower_posSemidef hX n, rfl, tensorPower_posSemidef hppt n⟩

end QatlibQuantumEntanglement.Papers.PptApprox09
