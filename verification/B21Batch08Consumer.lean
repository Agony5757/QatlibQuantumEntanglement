module

import QatlibQuantumEntanglement.Papers.CvqnnWitness25.KerrCutoff
import QatlibQuantumEntanglement.Papers.GhzDeath08.DephasedGhz
import QatlibQuantumEntanglement.Papers.LocalUnitary25.AffineReductions
import QatlibQuantumEntanglement.Papers.MubMaps17.MubMap
import QatlibQuantumEntanglement.Papers.OscWitness22.BalancedPrecession
import QatlibQuantumEntanglement.Papers.SimonPpt99.ReflectedCovariance
import QatlibQuantumEntanglement.Papers.SvmWitness21.WitnessScore
import QatlibQuantumEntanglement.Papers.WeakOptimal14.IdentityShift
import QatlibQuantumEntanglement.Papers.WeakOptimal14.PartialTransposeShift
import Mathlib.Tactic.NormNum

open Matrix
open QatlibQuantumEntanglement.Papers
open QatlibQuantumEntanglement.Concepts.Separability.ProductExpectation
open scoped ComplexOrder

example (X Y : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    LocalUnitary25.LocallyUnitaryEquivalent (LocalUnitary25.affineShift (-1) 2 X)
      (LocalUnitary25.affineShift (-1) 2 Y) ↔ LocalUnitary25.LocallyUnitaryEquivalent X Y :=
  LocalUnitary25.locallyUnitaryEquivalent_affineShift_iff X Y (by norm_num) 2

example :
    ¬ (SimonPpt99.uncertainty
      (SimonPpt99.reflection * SimonPpt99.squeezedCovariance (5 / 4) 1 * SimonPpt99.reflection)).PosSemidef := by
  rw [SimonPpt99.squeezedCovariance_ppt_iff]
  norm_num

example (σ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    ∃ (c : ℝ) (a : EuclideanSpace ℂ (Fin 2)) (b : EuclideanSpace ℂ (Fin 3)),
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ productExpectation (σ - (c : ℂ) • 1) a b = 0 := by
  obtain ⟨c, a, b, ha, hb, hzero, _, _⟩ := WeakOptimal14.exists_weaklyOptimal_identityShift σ
  exact ⟨c, a, b, ha, hb, hzero⟩

example : OscWitness22.quadratureScore (-1) 0 ≤ 2 / 3 :=
  OscWitness22.quadratureScore_le (-1) 0

example : CvqnnWitness25.kerrGate 4 2 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  CvqnnWitness25.kerrGate_unitary 4 2

example : 2 * CvqnnWitness25.layerParameterCount 3 1 = 42 :=
  CvqnnWitness25.twoLayer_parameterCounts.2.1

example (x : Fin 2 → ℝ) : (∑ j, (((-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) j) ^ 2) =
    ∑ j, x j ^ 2 :=
  MubMaps17.coefficientMix_sum_sq (-1) x (by simp)

example (p : ℝ) :
    (((diagonal ![(-1 : ℂ), 2]) *
      SvmWitness21.whiteNoiseBlend (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) p).trace.re < 0) ↔
      p < 2 / 3 := by
  have hρ : ((diagonal ![(-1 : ℂ), 2]) * Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)).trace.re < 0 := by
    norm_num [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two, Matrix.single_apply]
  have hW : 0 ≤ (diagonal ![(-1 : ℂ), 2]).trace.re / (Fintype.card (Fin 2) : ℝ) := by
    norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have h := SvmWitness21.whiteNoiseBlend_detected_iff hρ hW p
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two, Matrix.single_apply] at h ⊢
  exact h

example :
    (GhzDeath08.ghzWitness (3 / 4) * GhzDeath08.dephasedGhz 1 (Real.exp (-3 * 0 / 2))).trace.re < 0 :=
  (GhzDeath08.ghzWitness_detected_iff 0).mpr
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
