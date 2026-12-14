module

import QatlibQuantumEntanglement.Papers.ChipRnd24.TestScoreMixture
import QatlibQuantumEntanglement.Papers.FastRnd17.EmpiricalChshScores
import QatlibQuantumEntanglement.Papers.FullNetExp23.SourceWaveplateAngles
import QatlibQuantumEntanglement.Papers.GptRelabel25.ChshRelabelings
import QatlibQuantumEntanglement.Papers.HighDimChsh18.EvenBlockBornWeights
import QatlibQuantumEntanglement.Papers.SelfRnd14.BlochDeterminantWitness
import QatlibQuantumEntanglement.Papers.SpreadNet19.WernerStarCoherence
import QatlibQuantumEntanglement.Papers.TriPhoton24.TriangleHardyBorn

open QatlibQuantumEntanglement.Papers

example (m : Fin 3) :
    HighDimChsh18.blockWeight 3 m = (1 : ℝ) / 3 ∧
      (∑ j : Fin 3, HighDimChsh18.blockWeight 3 j) = 1 :=
  ⟨HighDimChsh18.block_weight_eq 3 (by decide) m,
    HighDimChsh18.total_block_weight_eq_one 3 (by decide)⟩

example :
    TriPhoton24.bornProbW0W0 (Real.pi / 4) = (1 / 12 : ℝ) ∧
      (TriPhoton24.bornProbW0W0 (Real.pi / 4)) ^ 2 ≠ TriPhoton24.bornProbW0W0 (Real.pi / 4) :=
  TriPhoton24.printed_eq12_counterexample

example :
    FullNetExp23.sourceVec (Real.pi / 8) = FullNetExp23.bellPhiPlus ∧
      FullNetExp23.sourceVec (Real.pi / 4) ≠ FullNetExp23.bellPhiPlus :=
  ⟨FullNetExp23.sourceVec_at_pi_div_eight, FullNetExp23.printed_pi_div_four_counterexample.2.2⟩

example :
    SelfRnd14.detWitness
      (fun x y => SelfRnd14.blochBorn (SelfRnd14.bb84State x) (SelfRnd14.bb84Axis y) true) = 1 :=
  SelfRnd14.bb84_witness_eq_one

example (γ₀ γ₁ γ₂ : Bool) (p : Bool → Bool → Bool → Bool → ℝ) :
    GptRelabel25.chshScore γ₀ γ₁ γ₂ p =
      GptRelabel25.chshScore false false false (GptRelabel25.relabelCorr γ₀ γ₁ γ₂ p) :=
  GptRelabel25.chshScore_eq_standard_relabeled γ₀ γ₁ γ₂ p

example (w : Fin 2 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (fA fB : Fin 2 → Bool → Bool) (wins : Fin 4 → Bool) :
    FastRnd17.centeredChsh (fun x y a b => ∑ i, w i * FastRnd17.detLocal (fA i) (fB i) x y a b) ≤ 0 ∧
      -(3 / 4 : ℝ) ≤ FastRnd17.empiricalCentered wins ∧
      FastRnd17.empiricalCentered wins ≤ (1 / 4 : ℝ) :=
  ⟨FastRnd17.lhv_centeredChsh_le_zero w hw hsum fA fB,
    FastRnd17.empiricalCentered_bounds (by decide) wins⟩

example (γ : ℝ) (hγ : γ ≠ 0) (ω : Fin 7 → ℝ) (hω : ∑ c : Fin 7, ω c = 1) (c : Fin 7) :
    ChipRnd24.honestScore γ ω none + (∑ i : Fin 7, ChipRnd24.honestScore γ ω (some i)) = 1 ∧
      ChipRnd24.honestScore γ ω (some c) / γ = ω c :=
  ⟨ChipRnd24.honestScore_sum_one γ ω hω, ChipRnd24.honestScore_conditional γ hγ ω c⟩

example (p : ℝ) :
    SpreadNet19.starGhzCoherence 3 p = (1 / 2 : ℝ) * (-p) ^ 3 ∧
      SpreadNet19.printedLocalVec true 0 0 * SpreadNet19.printedLocalVec false 0 0 +
        SpreadNet19.printedLocalVec true 0 1 * SpreadNet19.printedLocalVec false 0 1 = 1 :=
  ⟨SpreadNet19.starGhzCoherence_eq 3 p, SpreadNet19.printed_eq18_not_orthogonal.1⟩
