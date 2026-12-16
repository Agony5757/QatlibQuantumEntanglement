module

public import Qatlib.Concepts.Information.Entropy.Entanglement.Separability.EntanglementSeparability

/-!
# Separability

A small consumer-facing lemma for separability criteria, entanglement witnesses, and nonlocal correlations.
-/

@[expose] public section

namespace QatlibQuantumEntanglement.Concepts.Separability

open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Matrix
open scoped ComplexOrder

/-- A state whose partial transpose fails positivity is entangled. -/
theorem not_separable_of_not_ppt {D E : ℕ}
    (ρ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (h : ¬ (PartialTranspose ρ).PosSemidef) : ¬ IsSeparableState ρ :=
  fun hs => h (partialTranspose_posSemidef_of_isSeparableState ρ hs)

end QatlibQuantumEntanglement.Concepts.Separability
