module

import QatlibQuantumEntanglement.Papers.ChoiExtremal11.BiquadraticRescaling
import QatlibQuantumEntanglement.Papers.CycleIndex22.SmallCopyTests
import QatlibQuantumEntanglement.Papers.DensityShift11.ShiftedDensity
import QatlibQuantumEntanglement.Papers.LocalOrder24.OrderObstruction
import QatlibQuantumEntanglement.Papers.OptimalWit11.RankOneSubtraction
import QatlibQuantumEntanglement.Papers.PptMoments25.NewtonTests
import QatlibQuantumEntanglement.Papers.SymMeasure25.AugmentedCorrelations
import QatlibQuantumEntanglement.Papers.WitnessSpect07.NegativeSpectrum

open Matrix
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.PureStateMath
open QatlibQuantumEntanglement.Papers
open scoped ComplexOrder Kronecker

example :
    let ρ := LocalOrder24.productProbeLocal ⊗ₖ LocalOrder24.productProbeLocal
    IsSeparable ρ ∧ ρ.trace = 1 ∧
      (LocalOrder24.printedBellWitness * ρ).trace.re < 0 := by
  obtain ⟨hsep, htrace, ht⟩ := LocalOrder24.printedBellWitness_product_counterexample
  exact ⟨hsep, htrace, by rw [ht]; norm_num⟩

example (W : Matrix (Fin 6) (Fin 6) ℂ) (hW : W.IsHermitian) :
    ∃ (ρ : Matrix (Fin 6) (Fin 6) ℂ) (c γ : ℝ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ 0 ≤ c ∧ 0 < γ ∧ ρ - (c : ℂ) • 1 = (γ : ℂ) • W :=
  DensityShift11.exists_density_shift hW

example (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.trace = 1) :
    CycleIndex22.threeCopyAcceptance ρ = (1 + 3 * (ρ ^ 2).trace + 2 * (ρ ^ 3).trace) / 6 := by
  rw [CycleIndex22.threeCopyAcceptance_eq_trace_powers, hρ, one_pow, mul_one]

example (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hW : WitnessSpect07.SchmidtNonnegative 2 W)
    (ψ : QState (Fin 3 × Fin 3)) (hψ : ψ ≠ 0) (h : W *ᵥ ψ = (-1 : ℂ) • ψ) :
    2 < Qatlib.Concepts.FiniteLocc.LOCCProgram.schmidtRank ψ :=
  WitnessSpect07.rank_gt_of_negative_eigenvector hW hψ (by norm_num : (-1 : ℝ) < 0)
    (by simpa using h)

example (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (hW : ∀ v, v ≠ 0 → ¬ OptimalWit11.BlockPositive (W - OptimalWit11.vectorProjector v))
    (P : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hP : P.PosSemidef) (h0 : P ≠ 0) :
    ¬ OptimalWit11.BlockPositive (W - P) :=
  (OptimalWit11.no_positive_subtraction_iff_no_rankOne_subtraction W).mpr hW P hP h0

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hρ : ρ.IsHermitian)
    (h : ∀ k, 0 ≤ (PptMoments25.spectrumList (PptMoments25.partialTranspose_isHermitian hρ)).esymm k) :
    (partialTransposeRef ρ).PosSemidef :=
  (PptMoments25.ppt_iff_esymm_nonneg hρ).mpr h

example (ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hρ : IsSeparableMixed ρ)
    (G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (H : Fin 9 → Matrix (Fin 3) (Fin 3) ℂ)
    (u v : ℝ)
    (hu : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef → S.trace = 1 →
      ∑ i, Complex.normSq ((G i * S).trace) ≤ u)
    (hv : ∀ T : Matrix (Fin 3) (Fin 3) ℂ, T.PosSemidef → T.trace = 1 →
      ∑ j, Complex.normSq ((H j * T).trace) ≤ v) :
    (SymMeasure25.augmentedProbabilityMatrix 2 1 1 ρ G H).traceNorm ≤
      Real.sqrt (2 + u) * Real.sqrt (2 + v) := by
  simpa using SymMeasure25.traceNorm_of_augmentedProbabilityMatrix_le 2 1 1 u v ρ hρ G H hu hv

example (F : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (hF : ChoiExtremal11.BiquadraticExtremal F) :
    ChoiExtremal11.BiquadraticExtremal
      (ChoiExtremal11.rescale (fun _ : Fin 3 => (2 : ℝ)) F) :=
  (ChoiExtremal11.biquadraticExtremal_rescale_iff _ (fun _ => by norm_num) F).mpr hF
