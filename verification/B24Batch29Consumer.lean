module

import QatlibQuantumEntanglement.Papers.ElegantMulti22.MabkRecursion
import QatlibQuantumEntanglement.Papers.FullNetwork21.EndpointIndependence
import QatlibQuantumEntanglement.Papers.ParallelTilt16.ParallelTiltedTargets
import QatlibQuantumEntanglement.Papers.RobustGame24.PerfectGameSupport
import QatlibQuantumEntanglement.Papers.SepBiloc22.WernerCorrelationNormalization
import QatlibQuantumEntanglement.Papers.StarShare26.StarSourceFactorization
import QatlibQuantumEntanglement.Papers.SwapMeasure18.SwappedBellAmplitudes
import QatlibQuantumEntanglement.Papers.WeakStar22.WeakStarFactors

open QatlibQuantumEntanglement.Papers

example (v : Fin 2 × Fin 2 → ℂ) (h : ∑ p, Complex.normSq (v p) = 1) :
    (∑ p : Fin 2 × Fin 2, Complex.normSq (SwapMeasure18.conditioned v p.1 p.2)) = 1 / 4 :=
  SwapMeasure18.qubit_probability v h

example (p : Fin 3 → Bool → ℝ) (h : ∀ i, ∑ b, p i b = 1) :
    (∑ u : Fin 3 → Bool, ∏ i, p i (u i)) = 1 :=
  StarShare26.independent_normalized p h

example (c s : Fin 2 → ℝ) (h : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    (∑ u : Fin 2 → Bool × Bool, ParallelTilt16.amplitude c s u ^ 2) = 1 :=
  ParallelTilt16.amplitude_normalized c s h

example (base : ℝ) :
    WeakStar22.starValue base (fun _ : Fin 3 => WeakStar22.branchFactor (fun _ : Bool => 1) 1) = base :=
  WeakStar22.starValue_unit base

example : (ElegantMulti22.deterministic (List.replicate 4 (true, true))).1 = 1 :=
  ElegantMulti22.deterministic_attains 4

example (a b : Fin 4 → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    Real.sqrt |SepBiloc22.sumCorrelators a| + Real.sqrt |SepBiloc22.sumCorrelators b| ≠ 4.0642 :=
  SepBiloc22.printed_optimum_exceeds_bound a b ha hb

example (μ : Bool → ℝ) (p : Bool → Bool → ℝ) (accept : Bool → Bool → Bool)
    (hμ : ∑ q, μ q = 1) (hp : ∀ q, ∑ a, p q a = 1) :
    RobustGame24.winValue μ p accept + RobustGame24.lossValue μ p accept = 1 :=
  RobustGame24.score_partition μ p accept hμ hp

example :
    let p := fun a b c => (FullNetwork21.constantOutputs false a b c +
      FullNetwork21.constantOutputs true a b c) / 2
    (∑ b, p true b true) ≠ (∑ b, ∑ c, p true b c) * (∑ a, ∑ b, p a b true) :=
  FullNetwork21.mixture_endpoint_gap
