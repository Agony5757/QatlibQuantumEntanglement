module

import QatlibQuantumEntanglement.Papers.ApproxWit24.CapOrientation
import QatlibQuantumEntanglement.Papers.BellDiag21.MidpointDecomposition
import QatlibQuantumEntanglement.Papers.EbSeparable10.SeparablePreparation
import QatlibQuantumEntanglement.Papers.MultiMirror25.GhzMirror
import QatlibQuantumEntanglement.Papers.MumWitness19.RescaledMeasurement
import QatlibQuantumEntanglement.Papers.PptHitRun16.PptBall
import QatlibQuantumEntanglement.Papers.RelativWit09.DiagonalOptimization
import QatlibQuantumEntanglement.Papers.RelativWit09.WignerSpin
import QatlibQuantumEntanglement.Papers.WeylSep20.QubitWeyl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.PPTCompose26.Composition
open QatlibQuantumEntanglement.Concepts.Separability.CorrelationTraceNorm
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example : ¬ BellDiag21.antisymmetricSummand.PosDef :=
  BellDiag21.antisymmetricSummand_not_posDef

example (P Q : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.trace = 1) (hq : Q.trace = 1) :
    (MumWitness19.recenter P 2 * MumWitness19.recenter Q 2).trace.re =
      4 * (P * Q).trace.re - 3 / 2 := by
  rw [MumWitness19.recenter_gram _ _ _ (by decide) hp hq]
  norm_num
  ring

example :
    ApproxWit24.printedCapIntersection (![1, -1] : Fin 2 → ℝ) 1 = ∅ :=
  ApproxWit24.printedCapIntersection_empty_of_opposite _ (by norm_num) 0 1 (by simp)

example : RelativWit09.wignerSpin (3 / 5) 0 (4 / 5) 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  RelativWit09.wignerSpin_mem_unitaryGroup _ _ _ _ (by norm_num)

example : IsLeast {r : ℝ | ∃ U : Matrix (Fin 2) (Fin 2) ℝ, Uᵀ * U = 1 ∧
    r = 1 + (U * Matrix.diagonal ![2, -3]).trace} (-4) := by
  have h := RelativWit09.diagonalWitness_min (![2, -3] : Fin 2 → ℝ)
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

example (K σ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) :
    refMap (Fin 2) (measurePrepareMap K σ) (pureState (omegaVec 2)) =
      (((K 0)ᴴ * K 0)ᵀ ⊗ₖ σ 0) := by
  simpa [Fin.sum_univ_one] using EbSeparable10.measurePrepare_maxEntInput K σ

example (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    coefficientNorm (fun i => (ρ * WeylSep20.qubitWeylBasis i).trace) ^ 2 ≤ 1 :=
  WeylSep20.qubitWeyl_radius ρ hρ htr

example :
    (↑((MultiMirror25.ghzScale 3)⁻¹) : ℂ) •
      ((↑(MultiMirror25.ghzScale 3 / 2) : ℂ) • 1 - MultiMirror25.canonicalGhzWitness 3) =
        MultiMirror25.ghzProjector 3 :=
  MultiMirror25.ghzMirror_normalized (by decide)

example : PptHitRun16.centeredTraceSquare (PptHitRun16.faceCenter (0 : Fin 4)) = 1 / 12 := by
  rw [PptHitRun16.faceCenter_centeredTraceSquare _ (by decide)]
  norm_num
