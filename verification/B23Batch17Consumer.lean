module

import QatlibQuantumEntanglement.Papers.AlmostQuant23.MomentGramMatrix
import QatlibQuantumEntanglement.Papers.ChshLhv12.ChshEvaluationModels
import QatlibQuantumEntanglement.Papers.CommonCause12.ScreenedBellBound
import QatlibQuantumEntanglement.Papers.Disconnect15.BinaryChannelConcatenation
import QatlibQuantumEntanglement.Papers.FacetBell25.CollectiveBellCoordinates
import QatlibQuantumEntanglement.Papers.MeasureDep20.LosingSettingModel
import QatlibQuantumEntanglement.Papers.MultiSetBell09.MultiSettingRoots
import QatlibQuantumEntanglement.Papers.StrengthBell09.OrthogonalProductChsh

open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder

example (p : ℝ) : MeasureDep20.chshScore p = 4 - 8 * p :=
  MeasureDep20.chshScore_eq p

example (a b : Fin 3 → Bool) :
    MultiSetBell09.threeValue a b = -8 ∨ MultiSetBell09.threeValue a b = -4 ∨
      MultiSetBell09.threeValue a b = 0 ∨ MultiSetBell09.threeValue a b = 4 :=
  MultiSetBell09.three_roots a b

example (c θ : ℝ) (n : ℕ) :
    (∑ x, Disconnect15.inputProbability θ x * Disconnect15.iterate c n x true) =
      (1 + c ^ n * θ) / 2 :=
  Disconnect15.output_one c θ n

example (a b : Fin 4 → Bool) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, FacetBell25.sign (a i) * FacetBell25.sign (b j)) =
      FacetBell25.collective a * FacetBell25.collective b - FacetBell25.sameSite a b :=
  FacetBell25.offDiagonal_eq_collective a b

example (a a' b b' : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha' : a' ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hb' : b' ∈ Set.Icc (0 : ℝ) 1) :
    -1 ≤ CommonCause12.score a a' b b' ∧ CommonCause12.score a a' b b' ≤ 0 :=
  CommonCause12.screened_score_bounds a a' b b' ha ha' hb hb'

example (W : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) :
    (AlmostQuant23.moment W ψ).PosSemidef :=
  AlmostQuant23.moment_posSemidef W ψ

example (a a' b b' : ℝ) (ha : a ^ 2 + a' ^ 2 ≤ 1) (hb : b ^ 2 + b' ^ 2 ≤ 1) :
    |StrengthBell09.productScore a a' b b'| ≤ Real.sqrt 2 :=
  StrengthBell09.product_abs_le a a' b b' ha hb

example (a a' b b' : Bool) : |ChshLhv12.pointScore a a' b b'| = 2 :=
  ChshLhv12.pointScore_abs a a' b b'
