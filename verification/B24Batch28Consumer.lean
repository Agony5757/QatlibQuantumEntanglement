module

import QatlibQuantumEntanglement.Papers.AnyQubitSelf12.TiltedQubitTarget
import QatlibQuantumEntanglement.Papers.BilocalBranc11.IndependentSourceBilocal
import QatlibQuantumEntanglement.Papers.FullNetKey26.TwoBasisErrorRate
import QatlibQuantumEntanglement.Papers.HardySelf25.HardyAmplitudeTable
import QatlibQuantumEntanglement.Papers.ParallelChsh16.ParallelRegisterPhase
import QatlibQuantumEntanglement.Papers.SepMeasureNet26.AdaptiveSeparableEffects
import QatlibQuantumEntanglement.Papers.SeqNetwork22.WeakObserverBlocks
import QatlibQuantumEntanglement.Papers.SteerSelf20.AssemblageFidelityBound

open QatlibQuantumEntanglement.Papers

example : HardySelf25.contraction 1 1 1 1 (-1) 1 (-1) 1 (-1) = 1 := by
  simpa using HardySelf25.success_amplitude 1 1 1 1 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)

open scoped ComplexOrder in
example {I J : Type*} [Fintype I] [Fintype J]
    (A : Bool → Matrix I I ℂ) (B : Bool → Matrix J J ℂ)
    (hA : ∀ a, (A a).PosSemidef) (hB : ∀ b, (B b).PosSemidef) :
    (SepMeasureNet26.jointEffect A B (fun _ => A) (fun _ => B) true false).PosSemidef :=
  SepMeasureNet26.jointEffect_pos A B (fun _ => A) (fun _ => B) hA hB
    (fun _ => hA) (fun _ => hB) true false

example (p : Bool → ℝ) (hp : ∀ a, 0 ≤ p a) (h : ∑ a, p a = 1) :
    SteerSelf20.settingFidelity p p (fun _ => 1) = 1 :=
  SteerSelf20.settingFidelity_self p hp h

example (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |BilocalBranc11.edge false a b| + |BilocalBranc11.edge true a b| ≤ 1 :=
  BilocalBranc11.edge_budget a b ha hb

example : (∑ u : ParallelChsh16.Register 2, ∑ v : ParallelChsh16.Register 2,
    ParallelChsh16.target u v ^ 2) = 1 :=
  ParallelChsh16.target_normalized 2

example : 2 * Real.sqrt ((1 + (0 : ℝ)) / 2) * Real.sqrt ((1 - (0 : ℝ)) / 2) =
    Real.sqrt (1 - (0 : ℝ)^2) :=
  SeqNetwork22.coherence_factor 0 (by norm_num) (by norm_num)

example (c s : ℝ) :
    AnyQubitSelf12.zLeft (AnyQubitSelf12.target c s) =
      AnyQubitSelf12.zRight (AnyQubitSelf12.target c s) :=
  (AnyQubitSelf12.target_relations c s).1

example (t : Fin 3 → ℝ) :
    FullNetKey26.twoBasisError t ![1,0,0] ![0,1,0] = (2 - |t 0| - |t 1|) / 4 :=
  FullNetKey26.cartesian_error t
