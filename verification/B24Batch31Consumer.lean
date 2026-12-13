module

import QatlibQuantumEntanglement.Papers.ApparatusSelf03.PolarizationJointLaw
import QatlibQuantumEntanglement.Papers.CircuitSelf05.RealCircuitTransition
import QatlibQuantumEntanglement.Papers.ExpOneSided20.FineGrainedPredictability
import QatlibQuantumEntanglement.Papers.ExpRobust18.FidelityOperatorCertificate
import QatlibQuantumEntanglement.Papers.MagicRect21.MagicRectangleParity
import QatlibQuantumEntanglement.Papers.NetworkAssist23.CyclicHardyLocal
import QatlibQuantumEntanglement.Papers.OneSidedPure18.PureSchmidtAssemblage
import QatlibQuantumEntanglement.Papers.SteerOperator25.SteeringChshReference

open QatlibQuantumEntanglement.Papers

example (A : Bool → Bool → ℝ) (α β : Bool → ℝ)
    (hα : ∀ i, α i * α i = 1) (hrow : ∀ i, ∏ j, A i j = α i)
    (hopp : (∏ i, α i) * (∏ j, β j) = -1) :
    ¬ (∀ j, ∏ i, A i j = β j) :=
  MagicRect21.no_perfect_rectangle A α β hα hrow hopp

example (G : Matrix (Fin 2) (Fin 2) ℝ) :
    (CircuitSelf05.conjugate G (CircuitSelf05.basisProjector 0)) 1 1 = G 1 0 ^ 2 :=
  CircuitSelf05.transition_square G 0 1

example (c s : ℝ) (u : Fin 2 → ℝ) :
    (OneSidedPure18.conditioned c s u).trace = (c * u 0)^2 + (s * u 1)^2 :=
  OneSidedPure18.outcome_mass c s u

example (c s : ℝ) (h : c^2 + s^2 = 1) :
    let k : ℝ := (Real.sqrt 2)⁻¹
    2 * min (ExpOneSided20.sameOutputs c s 1 0 1 0) (ExpOneSided20.sameOutputs c s s c k k) - 1 =
      (2*c*s)^2 :=
  ExpOneSided20.predictability_concurrence c s h

example (u d : Bool → ℝ) (hu₀ : ∀ i, 0 ≤ u i) (hu₁ : ∀ i, u i ≤ 1)
    (hd₁ : ∀ i, d i ≤ 1) (h : ∀ i, d i * u (!i) = 0) :
    NetworkAssist23.success u ≤ NetworkAssist23.comparison d :=
  NetworkAssist23.local_success_le Bool.not u d hu₀ hu₁ hd₁ h

example : ExpRobust18.slope * (2 * Real.sqrt 2) - ExpRobust18.offset = 1 :=
  ExpRobust18.lower_at_ideal

example :
    let k : ℝ := (Real.sqrt 2)⁻¹
    let Z := SteerOperator25.Z
    let X := SteerOperator25.X
    let S := OneSidedPure18.conditioned k k
    SteerOperator25.steeringScore (k • Z + k • X) (k • Z - k • X)
      (S ![1,0]) (S ![0,1]) (S ![k,k]) (S ![-k,k]) = 2 * Real.sqrt 2 :=
  SteerOperator25.ideal_reference_optimum

example (a b : ℝ) : ApparatusSelf03.joint a b false false = Real.cos (a-b)^2/2 := by
  simpa using ApparatusSelf03.joint_eq a b false false
