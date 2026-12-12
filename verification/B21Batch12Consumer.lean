module

import QatlibQuantumEntanglement.Papers.BellDiag05.QubitBellOptimization
import QatlibQuantumEntanglement.Papers.ChoiFamily11.BoundaryZeroVectors
import QatlibQuantumEntanglement.Papers.CollPurity23.WhiteNoisePurity
import QatlibQuantumEntanglement.Papers.EquiFrame24.CoincidenceDesign
import QatlibQuantumEntanglement.Papers.LightLevels26.CollectiveVariance
import QatlibQuantumEntanglement.Papers.NptSubspace13.AntiDiagonalSubspace
import QatlibQuantumEntanglement.Papers.WernerSos10.OneCopyWerner
import QatlibQuantumEntanglement.Papers.WitnessInert20.QubitInertia

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example : Module.finrank ℂ (NptSubspace13.antiDiagonalKernel 3 4) = 2 * 3 :=
  NptSubspace13.finrank_antiDiagonalKernel 2 3

example (s t : ℝ) :
    (partialTransposeRef (pureState (WitnessInert20.pairSchmidt s t))).charpoly.roots =
      ({(s : ℂ) ^ 2, (s : ℂ) * t, -((s : ℂ) * t), (t : ℂ) ^ 2} : Multiset ℂ) :=
  WitnessInert20.partialSchmidt_roots s t

example (r : Fin 5 → ℝ) : 0 ≤ 5 * (∑ k, r k ^ 2) - (∑ k, r k) ^ 2 := by
  simpa using EquiFrame24.block_variation_nonneg r

example (α : ℝ) (h : 1 < α * 3) :
    ¬ (WernerSos10.partialWerner (I := Fin 3) α).PosSemidef := by
  apply WernerSos10.partialWerner_not_posSemidef_of_one_lt
  simpa using h

example (p : ℝ) :
    (CollPurity23.noisyBell p * CollPurity23.noisyBell p).trace =
      ((1 - 3 * p / 2 + 3 * p ^ 2 / 4 : ℝ) : ℂ) :=
  CollPurity23.noisyBell_trace_square p

example (x : ℝ) (hlo : 1 / 3 ≤ x) (hhi : x ≤ 1) :
    IsLeast {r : ℝ | ∃ u v, BellDiag05.Normalized u ∧ BellDiag05.Normalized v ∧
      r = BellDiag05.objective x u v} ((1 - x) / 4) :=
  BellDiag05.objective_min_second hlo hhi

example (a b c : ℝ) (ha : a < 1) (hc : 0 ≤ c) (hbc : b * c = (1 - a) ^ 2) :
    let t := c / (1 - a)
    star (ChoiFamily11.fourthProduct t) ⬝ᵥ
      (ChoiFamily11.sourceWitness a b c *ᵥ ChoiFamily11.fourthProduct t) = 0 :=
  ChoiFamily11.fourthProduct_is_zero ha hc hbc

example (X Y M N : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.trace = 1) (hY : Y.trace = 1) :
    LightLevels26.variance (X ⊗ₖ Y) (M ⊗ₖ 1 + 1 ⊗ₖ N) =
      LightLevels26.variance X M + LightLevels26.variance Y N :=
  LightLevels26.variance_product_additive X Y hX hY M N
