module

import QatlibQuantumEntanglement.Papers.Chessboard08.PolygonalBound
import QatlibQuantumEntanglement.Papers.GenuineXWit15.CutDecomposition
import QatlibQuantumEntanglement.Papers.MdiInputNoise20.UniformAdjoint
import QatlibQuantumEntanglement.Papers.MdiWitness12.LinearPayoff
import QatlibQuantumEntanglement.Papers.MirrorOptimal22.FlipMirror
import QatlibQuantumEntanglement.Papers.SicWitness20.IsotropicDetection
import QatlibQuantumEntanglement.Papers.Ultrafine18.RotatedTest
import QatlibQuantumEntanglement.Papers.XStateVol24.PptRegion
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open QatlibQuantumEntanglement.Concepts.Separability.MaxEntPair
open QatlibQuantumEntanglement.Concepts.Separability.MdiMeasurement
open QatlibQuantumEntanglement.Concepts.Separability.XBlocks
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example (a d : Bool → ℝ) (z : Bool → ℂ)
    (ha : ∀ b, 0 ≤ a b) (hd : ∀ b, 0 ≤ d b)
    (h : ∀ b, ‖z b‖ + ‖z (!b)‖ ≤
      Real.sqrt (a b * d b) + Real.sqrt (a (!b) * d (!b))) :
    ∃ P Q : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      xState Bool.involutive_not.toPerm a d z = P + partialTransposeRef Q :=
  GenuineXWit15.xState_decomposable_of_pair_budget Bool.involutive_not.toPerm
    Bool.involutive_not a d z ha hd h

example : ¬ (((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
    partialTransposeRef (maximallyEntangledProjector (I := Fin 3))).PosDef := by
  simpa using MirrorOptimal22.maximallyEntangled_mirror_not_posDef (0 : Fin 3)

example (a d : Bool → ℝ) (z : Bool → ℂ)
    (h : (xState Bool.involutive_not.toPerm a d z).PosSemidef ∧
      (partialTransposeRef (xState Bool.involutive_not.toPerm a d z)).PosSemidef) :
    Complex.normSq (z false) ≤ a true * d true :=
  (le_min_iff.mp (((XStateVol24.xState_ppt_iff Bool.involutive_not.toPerm
    Bool.involutive_not a d z).mp h false).2.2)).2

example {S : Type*} [Fintype S] (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (β : S → ℝ) (τ ν : S → Operator 2) :
    MdiWitness12.score β (fun j => jointOutcomeProbability (bellOutcome 2) (bellOutcome 2)
      (τ j) ρ (ν j)) < 0 ↔
        expectation ρ (∑ j, (β j : ℂ) • ((τ j).transpose ⊗ₖ (ν j).transpose)) < 0 :=
  MdiWitness12.ideal_score_negative_iff ρ β τ ν _ rfl

example (r : Fin 3 → ℝ) (hr : (∑ j, r j ^ 2) ≤ 1) :
    (∑ u : Bool, ∑ v : Bool, (SicWitness20.sicProbability r u v - 1 / 4) ^ 2) ≤ 1 / 12 :=
  SicWitness20.sic_centered_second_moment_le r hr

example :
    let t := (((Real.sqrt 3 : ℝ) : ℂ)⁻¹)
    ((((2 * SicWitness20.frameScale (Fin 2)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      ∑ uv, (SicWitness20.tetraEffect t uv).transpose ⊗ₖ SicWitness20.tetraEffect t uv) *
      SicWitness20.isotropicState (1 / 2)).trace.re < 0) := by
  dsimp
  have ht : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (SicWitness20.transposed_witness_detected_iff (by decide) _
    (SicWitness20.tetraEffect_second_moment _ ht) (1 / 2)).mpr (by norm_num)

example (ax ay az bx bY bz cx cy cz : ℝ)
    (ha : ax ^ 2 + ay ^ 2 + az ^ 2 ≤ 1)
    (hb : bx ^ 2 + bY ^ 2 + bz ^ 2 ≤ 1)
    (hc : cx ^ 2 + cy ^ 2 + cz ^ 2 ≤ 1) :
    |az * bz * cz| + |ax * (bx * cx + bY * cy)| + |ay * (bx * cy - bY * cx)| ≤ 1 :=
  Chessboard08.polygonal_product_bound _ _ _ _ _ _ _ _ _ ha hb hc

example (C L X : Matrix (Fin 4) (Fin 4) ℂ) (hX : X.trace = 1)
    (c q : ℝ) (hc : Ultrafine18.expectation C X ≤ c)
    (h : Ultrafine18.expectation (Ultrafine18.rotatedWitness C L c q 0) X < 0) :
    Ultrafine18.expectation (Ultrafine18.rotatedWitness C L c q (-1)) X < 0 :=
  Ultrafine18.detection_mono C L X c q (-1) 0 hX hc (by norm_num) (by norm_num) h

example (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hΨ : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
      P.PosSemidef → Q.PosSemidef → IsSeparable (Ψ (P ⊗ₖ Q)))
    (E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hE : IsSeparable E) :
    IsSeparable (Ψ E) :=
  MdiInputNoise20.adjoint_separable_of_product_positive Ψ hΨ hE
