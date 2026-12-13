module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Gram feasibility for finite orthogonal projectors

ArXiv:2104.13035v1, Eqs. (1)–(2), for the real finite vector representation.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.GraphSelf21

open Matrix

variable {V I : Type*} [Fintype I]

/-- The additional column is the normalized state vector and each event
column is the state after its event projector. -/
def columns (u : I → ℝ) (P : V → Matrix I I ℝ) : Matrix I (Option V) ℝ :=
  fun i j => match j with
    | none => u i
    | some v => (P v *ᵥ u) i

/-- The actual Gram matrix used as the finite feasibility witness. -/
def gram (u : I → ℝ) (P : V → Matrix I I ℝ) : Matrix (Option V) (Option V) ℝ :=
  (columns u P)ᴴ * columns u P

/-- Every such finite event Gram witness is positive semidefinite. -/
theorem gram_pos [Fintype V] (u : I → ℝ) (P : V → Matrix I I ℝ) : (gram u P).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (columns u P)

private theorem gram_entry (u : I → ℝ) (P : V → Matrix I I ℝ) (a b : Option V) :
    gram u P a b = (fun i => columns u P i a) ⬝ᵥ (fun i => columns u P i b) := by
  simp [gram, Matrix.mul_apply, dotProduct]

/-- The state entry has unit weight and every projective event has its
diagonal Gram entry equal to the state-event entry. -/
theorem event_constraints (u : I → ℝ) (P : V → Matrix I I ℝ)
    (hu : u ⬝ᵥ u = 1) (hP : ∀ v, (P v).IsSymm) (hId : ∀ v, P v * P v = P v) :
    gram u P none none = 1 ∧ ∀ v, gram u P (some v) (some v) = gram u P none (some v) := by
  refine ⟨?_,?_⟩
  · simpa [gram_entry, columns] using hu
  · intro v
    simp only [gram_entry, columns]
    rw [(hP v).dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hId v]

/-- Orthogonal event projectors produce the required zero off-diagonal Gram
entry along the exclusivity graph. -/
theorem edge_constraint (u : I → ℝ) (P : V → Matrix I I ℝ)
    (a b : V) (hP : (P a).IsSymm) (hzero : P a * P b = 0) :
    gram u P (some a) (some b) = 0 := by
  simp only [gram_entry, columns]
  rw [dotProduct_comm, hP.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hzero,
    Matrix.zero_mulVec, dotProduct_zero]

end QatlibQuantumEntanglement.Papers.GraphSelf21
