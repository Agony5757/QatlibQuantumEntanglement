module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Path coincidence in hyperentanglement-assisted purification

ArXiv:2510.18562v1, §2 and Supplemental Material: equal path amplitudes and
coincidence branches for the deterministic CNOT/path-discard operation.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Papers.ChipPurif25

/-- Independent polarization and spatial bit-flip branches. -/
inductive FlipError where
  | none
  | polarization
  | path
  | both
  deriving DecidableEq

/-- Whether the CNOT/path-discard operation leaves a detected photon pair. -/
def keepsCoincidence : FlipError → Bool
  | .none => true
  | .both => true
  | .polarization => false
  | .path => false

/-- Whether the accepted polarization branch is the intended Bell branch. -/
def acceptedBellBranch : FlipError → Bool
  | .none => true
  | .both => true
  | .polarization => false
  | .path => false

/-- A polarization-only bit flip is rejected by the path coincidence filter. -/
theorem polarization_flip_rejected : keepsCoincidence .polarization = false := rfl

/-- A path-only bit flip is rejected by the path coincidence filter. -/
theorem path_flip_rejected : keepsCoincidence .path = false := rfl

/-- The no-error branch is retained as the intended Bell branch. -/
theorem no_error_accepted :
    keepsCoincidence .none = true ∧ acceptedBellBranch .none = true := by
  exact ⟨rfl, rfl⟩

/-- The simultaneous-flip branch is retained in the intended accepted branch. -/
theorem simultaneous_flip_accepted :
    keepsCoincidence .both = true ∧ acceptedBellBranch .both = true := by
  exact ⟨rfl, rfl⟩

/-- Hadamard conversion uses the same coincidence branches for phase-flip errors. -/
def phaseToBitError (error : FlipError) : FlipError := error

/-- Phase-to-bit conversion preserves every acceptance decision. -/
theorem phase_conversion_branches (error : FlipError) :
    keepsCoincidence (phaseToBitError error) = keepsCoincidence error ∧
      acceptedBellBranch (phaseToBitError error) = acceptedBellBranch error := by
  exact ⟨rfl, rfl⟩

/-- Sum of the four squared amplitudes in the product of two equal Bell states. -/
noncomputable def bellProductNorm : ℝ := 4 * (1 / 2 : ℝ) ^ 2

/-- Four path-polarization amplitudes of magnitude one half are normalized. -/
theorem bellProductNorm_eq_one : bellProductNorm = 1 := by
  norm_num [bellProductNorm]

end QatlibQuantumEntanglement.Papers.ChipPurif25
