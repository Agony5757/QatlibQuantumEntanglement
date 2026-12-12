module

import QatlibQuantumEntanglement.Papers.BlindGraph23.ColorProjectors
import QatlibQuantumEntanglement.Papers.InverseMap15.RestrictedAdjoint
import QatlibQuantumEntanglement.Papers.PhBell07.WernerExample
import QatlibQuantumEntanglement.Papers.PptPovm12.MaxEntDiscrimination
import QatlibQuantumEntanglement.Papers.QubitNonlin20.QubitBlockWitness
import QatlibQuantumEntanglement.Papers.QuditStab25.StabilizerSpectrum
import QatlibQuantumEntanglement.Papers.SpinMoments23.CenteredMoments
import QatlibQuantumEntanglement.Papers.WitSurvey14.FlipWitness
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Concepts.Separability.GroupedPowers
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder

example (E : Matrix ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ℂ)
    (hE : (partialTransposeRef E).PosSemidef)
    (hzero : (tensorPower PptPovm12.complementDensity 2 * E).trace = 0) :
    (tensorPower maximallyEntangledProjector 2 * E).trace = 0 :=
  PptPovm12.no_unambiguous_ppt_effect (I := Fin 2) (by decide) 2 E hE hzero

example :
    let s := BlindGraph23.pathWrongLabel
    let ρ : Matrix BlindGraph23.PathLabel BlindGraph23.PathLabel ℂ := Matrix.single s s 1
    (BlindGraph23.plusProjector (BlindGraph23.pathGenerator 0 * BlindGraph23.pathGenerator 2) *
      ρ).trace = 1 :=
  BlindGraph23.pathParity_false_accept.1

example : 0 ≤ (2 : ℝ) * 1 + 1 / 2 - 2 * (3 / 5) :=
  (SpinMoments23.duan_nonneg_of_centered_moment
    (a := 1) (b := 1) (cross := 3 / 5) (mixed := 4 / 5) (by norm_num) (by norm_num)
    (by norm_num) (s := 2) (by norm_num)).2

example : (WitSurvey14.wernerDensity (I := Fin 2) (3 / 4)).trace = 1 :=
  (WitSurvey14.werner_trace_and_flip (I := Fin 2) (by decide) (3 / 4)).1

example : (1 : ℝ) * 1 - (-2) ^ 2 < 0 :=
  QubitNonlin20.nonlinear_detects_of_linear_negative (by norm_num) (by norm_num) (by norm_num)

example : ¬ (partialTransposeRef (PhBell07.generalizedWerner (1 / 2) (3 / 5) (4 / 5))).PosSemidef := by
  rw [PhBell07.generalizedWerner_ppt_iff (by norm_num) (by norm_num)]
  norm_num

example (X : Matrix (Fin 3) (Fin 3) ℂ) :
    InverseMap15.inverseReduction (Fin 3) (InverseMap15.reduction (Fin 3) X) = X :=
  InverseMap15.inverseReduction_reduction (by decide) X

example :
    (QuditStab25.generatorWitness (J := Fin 2) 3 * Matrix.single 0 0 1).trace.re < 0 :=
  (QuditStab25.generatorWitness_target_negative (J := Fin 2) (d := 3) (by decide)).2
