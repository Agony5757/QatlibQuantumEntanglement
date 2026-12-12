module

import QatlibQuantumEntanglement.Concepts.Separability.PPT

open Qatlib.Concepts.FiniteLocc.LOCCProgram
open QatlibQuantumEntanglement.Concepts.Separability
open Matrix
open scoped ComplexOrder

example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : ¬ (PartialTranspose ρ).PosSemidef) : ¬ IsSeparableState ρ :=
  not_separable_of_not_ppt ρ h
