module

import QatlibQuantumEntanglement.Papers.CausalSep20.TwoQubitMinors
import QatlibQuantumEntanglement.Papers.ConvexWitness09.BallOptimization
import QatlibQuantumEntanglement.Papers.PptApprox09.TensorPower
import QatlibQuantumEntanglement.Papers.PptChannelCost26.RankFeasibility
import QatlibQuantumEntanglement.Papers.PptMetrology17.PureFisher
import QatlibQuantumEntanglement.Papers.RealWitness24.RealPart
import QatlibQuantumEntanglement.Papers.SuperWitness16.FinerStates
import QatlibQuantumEntanglement.Papers.WitnessEnvelope25.TransposeWitness

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath.Reflection
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example (W X : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hreal : RealWitness24.entrywiseConj W = W) (hX : X.PosSemidef)
    (htrace : X.trace = 1) (hdet : RealWitness24.Detects W X) :
    (RealWitness24.realPart X).PosSemidef ∧ (RealWitness24.realPart X).trace = 1 ∧
      ¬ IsSeparable (RealWitness24.realPart X) :=
  ⟨RealWitness24.realPart_posSemidef hX,
    RealWitness24.trace_realPart_eq_one hX.isHermitian htrace,
    RealWitness24.not_separable_realPart_of_real_witness hreal hX.isHermitian hdet⟩

example (X : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (hX : X.PosSemidef) (htrace : X.trace = 1) (hppt : (partialTransposeRef X).PosSemidef) :
    (PptApprox09.tensorPower X 3).PosSemidef ∧
      (PptApprox09.tensorPower X 3).trace = 1 ∧
      (partialTransposeRef (PptApprox09.tensorPower X 3)).PosSemidef :=
  PptApprox09.ppt_density_tensorPower hX htrace hppt 3

example :
    PptMetrology17.spectralFisher (fun i : Fin 2 × Fin 2 => if i = (0, 0) then 1 else 0)
      (PptMetrology17.spinInProbeBasis ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ PptMetrology17.spinInProbeBasis) = 2 :=
  PptMetrology17.two_qubit_product_spin_fisher

example :
    let ρ := outerProduct CausalSep20.rotatedBellKet
    CausalSep20.pptMinor ρ 1 = 0 ∧ ¬ (partialTransposeRef ρ).PosSemidef := by
  obtain ⟨_, _, hminors, hnpt⟩ := CausalSep20.rotatedBell_two_minors_zero_not_ppt
  exact ⟨hminors 1, hnpt⟩

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hρ : IsSeparable ρ) :
    (WitnessEnvelope25.transposeWitness id (Fin.castLE (by decide : 2 ≤ 3)) ρ).PosSemidef :=
  WitnessEnvelope25.transposeWitness_posSemidef_of_separable _ _ hρ

example (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsSeparable σ) :
    SuperWitness16.Finer ρ (((1 - (1 / 3 : ℝ) : ℝ) : ℂ) • ρ + ((1 / 3 : ℝ) : ℂ) • σ) :=
  SuperWitness16.finer_than_separable_mixture hσ (by norm_num) (by norm_num)

example (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (W Q D : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 3)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 3)) ℂ)
    (s : ℝ) (h : PptChannelCost26.Feasible 2 ρ σ W Q D s) :
    PptChannelCost26.Feasible 3 ρ σ W Q D s :=
  PptChannelCost26.feasible_mono (by decide) (by decide) h

example (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)),
      ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ConvexWitness09.objective T u v = 1 - ‖T‖ :=
  ConvexWitness09.exists_objective_eq_sub_opNorm T
